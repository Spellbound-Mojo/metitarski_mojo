"""Expose release metadata from pixi.toml and protect LaTeX math spans for MathJax."""
from html import escape as html_escape
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parent.parent

# Match fenced code blocks, inline code spans, display math $$...$$, or inline math $...$.
_MATH_TOKEN_RE = re.compile(
    r"(?P<fence>^```[^\n]*\n[\s\S]*?^```[ \t]*$)"
    r"|(?P<code>`+[^`]*?`+)"
    r"|(?P<display>\$\$(?P<dbody>[\s\S]+?)\$\$)"
    r"|(?P<inline>(?<!\\)\$(?!\s)(?P<ibody>[^\n$]*?[^\s\\$]|[^\s\\$])\$(?!\d))",
    re.MULTILINE,
)

_PAGE_MATH: dict[str, list[tuple[str, str]]] = {}


def _extract_ver(spec: str, major_minor_only: bool = False) -> str:
    pattern = r"[=<>~^ ]*(\d+\.\d+)" if major_minor_only else r"[=<>~^ ]*(\d+\.\d+(?:\.\d+)?)"
    match = re.match(pattern, spec)
    return match[1] if match else spec


def on_config(config):
    pixi = tomllib.loads((ROOT / "pixi.toml").read_text())
    deps = pixi.get("dependencies", {})
    config.extra["version"] = pixi["workspace"]["version"]
    config.extra["mojo"] = _extract_ver(deps.get("mojo", "1.2.0"), major_minor_only=True)
    config.extra["apn_mojo"] = _extract_ver(deps.get("apn_mojo", "1.0.2"))
    config.extra["poly_mojo"] = _extract_ver(deps.get("poly_mojo", "1.0.2"))
    return config


def on_page_markdown(markdown, page, config, files):
    """Stash LaTeX math spans before python-markdown can mangle underscores or backslashes."""
    key = page.file.src_uri
    bucket: list[tuple[str, str]] = []

    def _replace(match: re.Match[str]) -> str:
        if match.group("fence") or match.group("code"):
            return match.group(0)
        idx = len(bucket)
        token = f"MTMATHPH{idx}END"
        if match.group("display"):
            bucket.append(("display", match.group("dbody").strip()))
        else:
            bucket.append(("inline", match.group("ibody")))
        return token

    out = _MATH_TOKEN_RE.sub(_replace, markdown)
    if bucket:
        _PAGE_MATH[key] = bucket
    else:
        _PAGE_MATH.pop(key, None)
    return out


def on_page_content(html, page, config, files):
    """Restore stashed LaTeX spans as MathJax `.arithmatex` elements."""
    bucket = _PAGE_MATH.pop(page.file.src_uri, None)
    if not bucket:
        return html
    for idx, (kind, body) in enumerate(bucket):
        token = f"MTMATHPH{idx}END"
        safe = html_escape(body, quote=False)
        if kind == "display":
            repl = f'<div class="arithmatex">\\[{safe}\\]</div>'
        else:
            repl = f'<span class="arithmatex">\\({safe}\\)</span>'
        html = html.replace(token, repl, 1)
    return html
