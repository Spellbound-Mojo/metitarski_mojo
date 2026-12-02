"""Build strict MkDocs, then inspect rendered links, anchors, assets, and search index."""
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
CONTENT = ROOT / "docs" / "content"


class Page(HTMLParser):
    def __init__(self, text: str):
        super().__init__()
        self.ids: set[str] = set()
        self.links: list[str] = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        attr_map = dict(attrs)
        if "id" in attr_map:
            assert attr_map["id"] not in self.ids, f"Duplicate HTML id: {attr_map['id']}"
            self.ids.add(attr_map["id"])
        for name in ("href", "src"):
            if name in attr_map:
                self.links.append(attr_map[name])


def site_prefix() -> str:
    """Path the site is served under from `site_url` (e.g. `/metitarski_mojo/`), or `/`."""
    found = re.search(r"^site_url:\s*(\S+)", (ROOT / "mkdocs.yml").read_text(), re.M)
    return urlsplit(found[1]).path.rstrip("/") + "/" if found else "/"


def search_location(page: Path) -> str:
    """Match MkDocs directory URLs, including section landing pages."""
    location = page.with_suffix("").as_posix()
    if location == "index":
        return ""
    return location.removesuffix("/index") + "/"


def audit_site(site: Path, prefix: str = "/", content: Path = CONTENT) -> dict[str, int]:
    pages = {p: Page(p.read_text()) for p in site.rglob("*.html")}
    checked = 0
    for path, page in pages.items():
        for link in page.links:
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            if url.path.startswith("/"):
                assert url.path.startswith(prefix), f"Link outside the site: {path}: {link}"
                target = (site / unquote(url.path[len(prefix):])).resolve()
            else:
                target = (path.parent / unquote(url.path)).resolve() if url.path else path
            if target.is_dir():
                target = target / "index.html"
            assert target.is_relative_to(site), f"Link escapes site: {path}: {link}"
            assert target.is_file(), f"Missing site target: {path}: {link}"
            if url.fragment and target in pages:
                assert unquote(url.fragment) in pages[target].ids, f"Missing anchor: {path}: {link}"
            checked += 1

    search = json.loads((site / "search" / "search_index.json").read_text())
    indexed = {d["location"].split("#")[0] for d in search["docs"]}
    for page in content.rglob("*.md"):
        location = search_location(page.relative_to(content))
        assert location in indexed, f"Unindexed documentation page: {page}"

    for stylesheet in site.rglob("*.css"):
        for raw in re.findall(r"url\(([^)]+)\)", stylesheet.read_text()):
            url = urlsplit(raw.strip().strip("\"'"))
            if url.scheme or url.netloc or not url.path:
                continue
            target = (stylesheet.parent / unquote(url.path)).resolve()
            assert target.is_relative_to(site) and target.is_file(), f"Missing CSS asset: {stylesheet}: {raw}"
            checked += 1

    return dict(html_pages=len(pages), local_targets=checked, search_documents=len(search["docs"]))


def main() -> int:
    subprocess.run([sys.executable, "-m", "mkdocs", "build", "--strict"], cwd=ROOT, check=True)
    result = dict(passed=True, rendered=audit_site((ROOT / ".cache" / "docs-site").resolve(), site_prefix()))
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
