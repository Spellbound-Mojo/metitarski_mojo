"""Generate clean, task-organized API reference pages from Mojo sources.

Produces four scannable reference pages under `docs/content/reference/`:

  - `mojo-api.md`        — High-Level Mojo API (`Context`, `Solver`, `Expr`, `Formula`, `Func`, `prove`, `check_sat`, `refute`, special functions, comparisons, axioms)
  - `prover-api.md`      — Prover, TPTP & Term Arena (`Prover`, `ProverConfig`, `ProveResult`, `prove_staged`, TPTP parsers, `TermArena`, `Clause`, `MTProof`)
  - `rcf-and-axioms.md`  — RCF Engine, Splitting & Axioms (`RCFEngine`, `RCFStats`, `univar_cad`, `SplitStack`, `AxiomDef`, `BoundRecord`, `preflight_refute`, `RewriteSet`, KBO)
  - `judgment-bridge.md` — Proof Verification (`MetiTarskiEngine`, `DomainContext`, `JudgmentRecipe`, `reconstruct_recipe`)

Usage: python scripts/gen_docs.py
"""

from dataclasses import dataclass, field
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SRC_MT = ROOT / "src" / "metitarski"
SRC_MJ = ROOT / "src" / "metitarski_judgment"
REF_DIR = ROOT / "docs" / "content" / "reference"

THEME_RESERVED_IDS = {
    "main",
    "site-nav",
    "nav-toggle",
    "theme-toggle",
    "search-query",
    "search-results",
}


@dataclass
class ConstItem:
    name: str
    decl: str
    module: str


@dataclass
class FieldItem:
    name: str
    type_str: str
    doc: str = ""


@dataclass
class FuncItem:
    name: str
    signature: str
    doc: str = ""
    module: str = ""


@dataclass
class StructItem:
    name: str
    header: str
    doc: str = ""
    fields: list[FieldItem] = field(default_factory=list)
    methods: list[FuncItem] = field(default_factory=list)
    module: str = ""


@dataclass
class ParsedModule:
    rel_path: str
    module_doc: str = ""
    consts: list[ConstItem] = field(default_factory=list)
    structs: list[StructItem] = field(default_factory=list)
    functions: list[FuncItem] = field(default_factory=list)


def _slug(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9_-]+", "-", text.lower()).strip("-")
    if s in THEME_RESERVED_IDS or not s:
        s = f"api-{s}"
    return s


def _read_docstring(lines: list[str], idx: int, min_indent: int) -> tuple[str, int]:
    n = len(lines)
    j = idx
    while j < n and lines[j].strip() == "":
        j += 1
    if j >= n:
        return "", idx
    line = lines[j]
    indent = len(line) - len(line.lstrip(" "))
    stripped = line.strip()
    if indent < min_indent or not stripped.startswith('"""'):
        return "", idx
    rest = stripped[3:]
    if '"""' in rest:
        doc = rest.split('"""', 1)[0].strip()
        return doc, j + 1
    parts = [rest] if rest else []
    j += 1
    while j < n:
        cur = lines[j]
        if '"""' in cur:
            before = cur.split('"""', 1)[0].strip()
            if before:
                parts.append(before)
            return "\n".join(parts).strip(), j + 1
        parts.append(cur.strip())
        j += 1
    return "\n".join(parts).strip(), j


def _read_signature(lines: list[str], start: int) -> tuple[str, int]:
    buf: list[str] = []
    depth = 0
    j = start
    n = len(lines)
    while j < n:
        raw = lines[j].rstrip()
        stripped = raw.strip()
        code_part = stripped.split("#", 1)[0].rstrip()
        buf.append(stripped)
        for ch in code_part:
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth = max(0, depth - 1)
        if depth == 0 and code_part.endswith(":"):
            break
        j += 1
    if len(buf) == 1:
        sig = buf[0].rstrip(":")
    else:
        joined = " ".join(s.split("#", 1)[0].strip() for s in buf)
        joined = re.sub(r"\(\s+", "(", joined)
        joined = re.sub(r",\s*\)", ")", joined)
        joined = re.sub(r"\s+\)", ")", joined)
        joined = re.sub(r"\s+:", ":", joined)
        sig = joined.rstrip(":").strip()
        if len(sig) > 84 and "(" in sig:
            head, tail = sig.split("(", 1)
            paren_depth = 0
            close_idx = -1
            for k, ch in enumerate(tail):
                if ch in "([":
                    paren_depth += 1
                elif ch in ")]":
                    if paren_depth == 0 and ch == ")":
                        close_idx = k
                        break
                    paren_depth -= 1
            if close_idx != -1:
                params_raw = tail[:close_idx]
                ret_part = tail[close_idx + 1 :].strip()
                params: list[str] = []
                cur = []
                pdepth = 0
                for ch in params_raw:
                    if ch in "([":
                        pdepth += 1
                    elif ch in ")]":
                        pdepth = max(0, pdepth - 1)
                    if ch == "," and pdepth == 0:
                        item = "".join(cur).strip()
                        if item:
                            params.append(item)
                        cur = []
                    else:
                        cur.append(ch)
                last = "".join(cur).strip()
                if last:
                    params.append(last)
                if len(params) >= 2:
                    body = ",\n    ".join(params)
                    sig = f"{head}(\n    {body},\n){(' ' + ret_part) if ret_part else ''}"
    return sig, j + 1


def _is_internal_ctor(sig: str) -> bool:
    """Hide copy constructors and internal `_ContextOwner` wrapping constructors."""
    return "*, copy: Self" in sig or "_ContextOwner" in sig


def parse_mojo_file(path: Path) -> ParsedModule:
    text = path.read_text()
    lines = text.splitlines()
    rel = path.relative_to(ROOT).as_posix()
    mod = ParsedModule(rel_path=rel)
    n = len(lines)
    i = 0

    mod_doc, next_i = _read_docstring(lines, 0, 0)
    if mod_doc:
        mod.module_doc = mod_doc
        i = next_i

    while i < n:
        line = lines[i]
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))

        if indent != 0 or not stripped or stripped.startswith("#"):
            i += 1
            continue

        m_const = re.match(r"^comptime\s+([A-Za-z][A-Za-z0-9_]*)\b", stripped)
        if m_const:
            name = m_const.group(1)
            if not name.startswith("_"):
                decl = stripped.split("#", 1)[0].strip()
                mod.consts.append(ConstItem(name=name, decl=decl, module=rel))
            i += 1
            continue

        m_struct = re.match(r"^struct\s+([A-Za-z][A-Za-z0-9_]*)\b.*:", stripped)
        if m_struct:
            sname = m_struct.group(1)
            header = stripped.rstrip(":")
            i += 1
            sdoc, i = _read_docstring(lines, i, 4)
            sitem = StructItem(name=sname, header=header, doc=sdoc, module=rel)

            while i < n:
                sline = lines[i]
                sstrip = sline.strip()
                sindent = len(sline) - len(sline.lstrip(" "))
                if sstrip and not sstrip.startswith("#") and sindent == 0:
                    break
                if sindent == 4:
                    m_var = re.match(r"^var\s+([A-Za-z][A-Za-z0-9_]*)\s*:\s*(.+)$", sstrip)
                    if m_var:
                        fname = m_var.group(1)
                        ftype = m_var.group(2).split("#", 1)[0].strip()
                        i += 1
                        fdoc, i = _read_docstring(lines, i, 4)
                        if not fname.startswith("_"):
                            sitem.fields.append(FieldItem(name=fname, type_str=ftype, doc=fdoc))
                        continue
                    m_meth = re.match(r"^(?:def|fn)\s+([A-Za-z_][A-Za-z0-9_]*)\s*[\(\[]", sstrip)
                    if m_meth:
                        mname = m_meth.group(1)
                        sig, i = _read_signature(lines, i)
                        mdoc, i = _read_docstring(lines, i, 8)
                        is_public = (not mname.startswith("_")) or mname in ("__init__", "__call__", "__eq__", "__ne__")
                        if is_public and not _is_internal_ctor(sig):
                            sitem.methods.append(FuncItem(name=mname, signature=sig, doc=mdoc, module=rel))
                        continue
                i += 1

            if not sname.startswith("_"):
                mod.structs.append(sitem)
            continue

        m_fn = re.match(r"^(?:def|fn)\s+([A-Za-z_][A-Za-z0-9_]*)\s*[\(\[]", stripped)
        if m_fn:
            fname = m_fn.group(1)
            sig, i = _read_signature(lines, i)
            fdoc, i = _read_docstring(lines, i, 4)
            if not fname.startswith("_"):
                mod.functions.append(FuncItem(name=fname, signature=sig, doc=fdoc, module=rel))
            continue

        i += 1

    return mod


class AnchorTracker:
    def __init__(self) -> None:
        self.used: set[str] = set(THEME_RESERVED_IDS)

    def claim(self, raw: str) -> str:
        base = _slug(raw)
        cand = base
        idx = 2
        while cand in self.used:
            cand = f"{base}-{idx}"
            idx += 1
        self.used.add(cand)
        return cand


def _clean_doc(doc: str) -> str:
    if not doc:
        return ""
    return "\n".join(ln.strip() for ln in doc.splitlines()).strip()


def _one_line(doc: str) -> str:
    if not doc:
        return "—"
    first_para = _clean_doc(doc).split("\n\n", 1)[0]
    line = " ".join(first_para.splitlines())
    # In python-markdown tables, pipes inside backticks don't split cells and `\|` prints literally.
    out_parts: list[str] = []
    for idx, seg in enumerate(line.split("`")):
        out_parts.append(seg if idx % 2 == 1 else seg.replace("|", "\\|"))
    return "`".join(out_parts)


def _compact_sig(sig: str) -> str:
    """Turn a Mojo method/function signature into a clean single-line call signature."""
    s = " ".join(sig.split())
    s = re.sub(r"^def\s+", "", s)
    s = re.sub(r"\(\s*", "(", s)
    s = re.sub(r",\s*\)", ")", s)
    s = re.sub(r"\s*\)", ")", s)
    # Strip leading `self` / `mut self` / `out self` parameter for readability in method tables.
    s = re.sub(r"\(\s*(?:out|mut|imm|var)\s+self\s*,\s*", "(", s)
    s = re.sub(r"\(\s*self\s*,\s*", "(", s)
    s = re.sub(r"\(\s*(?:out|mut|imm|var)\s+self\s*\)", "()", s)
    s = re.sub(r"\(\s*self\s*\)", "()", s)
    return s.replace("|", "\\|")


# Clear field descriptions so no struct table shows blank "—" notes.
FIELD_DOCS: dict[tuple[str, str], str] = {
    # ProverConfig
    ("ProverConfig", "max_given"): "Maximum given-clause loop iterations (default `500`)",
    ("ProverConfig", "max_clauses"): "Maximum clauses admitted into the waiting queue (default `4000`)",
    ("ProverConfig", "max_alg_clause_syms"): "Symbol-size limit for algebraic clauses (default `120`)",
    ("ProverConfig", "rcf_rlimit"): "Z3 resource-limit cap per query (default `100_000`)",
    ("ProverConfig", "rcf_tlimit_ms"): "Per-query Z3 time cap in milliseconds (default `250`)",
    ("ProverConfig", "time_limit_ms"): "Overall prover wall-clock budget in ms (`0` = no wall limit)",
    ("ProverConfig", "axiom_tier"): "Auto-included bound tier (`0` = fast compact bounds, `1` = extended higher-order bounds)",
    ("ProverConfig", "max_split_depth"): "Maximum `SplitStack` case-split nesting depth (default `100`)",
    ("ProverConfig", "use_splitting"): "Enable case splitting on ground clauses with 2+ non-algebraic literals",
    ("ProverConfig", "use_algebraic_subsumption"): "Drop clauses algebraically implied by active polynomial facts",
    ("ProverConfig", "use_preflight_refute"): "Run fast numerical counterexample sampling before saturation",
    ("ProverConfig", "optimize_proof"): "Minimize unsat-core premises post-hoc to keep proof cones compact",
    ("ProverConfig", "trace"): "Print diagnostic trace lines during saturation (default `False`)",
    ("ProverConfig", "use_sos"): "Hard-enforce set-of-support restriction (`False` = soft 2× weight penalty, matching Original MetiTarski)",
    ("ProverConfig", "max_run_outside_sos"): "Maximum consecutive non-SOS given clauses before switching focus (default `150`)",
    ("ProverConfig", "rerun_high_max_alg"): "Retry in-place with `max_alg_clause_syms = 1001` preserving level-0 clauses on exhaustion",
    ("ProverConfig", "quick_alg_simp"): "Use fast bounded RCF queries during algebraic literal deletion and subsumption",
    ("ProverConfig", "use_quotient_zero_split"): "Enable direct ground quotient sign-splitting rule",
    ("ProverConfig", "use_sturm_deduce"): "Enable Sturm-based special-function bound deduction on nonlinear literals",
    ("ProverConfig", "max_weight"): "Maximum waiting-clause priority weight (`0` disables the limit)",
    ("ProverConfig", "faithful_nonground_arith"): "Preserve Original MetiTarski's non-ground arithmetic treatment",
    ("ProverConfig", "skip_piecewise_eq_split"): "Skip piecewise equality splitting in faithful mode",
    # ProveResult
    ("ProveResult", "status"): "`STATUS_PROVED`, `STATUS_EXHAUSTED`, `STATUS_LIMIT`, or `STATUS_COUNTEREXAMPLE`",
    ("ProveResult", "given_steps"): "Number of given-clause iterations executed",
    ("ProveResult", "clauses_generated"): "Total clauses generated during search",
    ("ProveResult", "total_splits"): "Number of `SplitStack` case splits pushed",
    ("ProveResult", "total_backtracks"): "Number of `SplitStack` backtracks / backjumps",
    ("ProveResult", "proof_root"): "Root `ProofId` of the empty clause (`NO_PROOF` if not proved)",
    ("ProveResult", "proof"): "Recorded `MTProof` DAG (use `proof.extract_cone(proof_root)` or `ctx.format_proof(res)`)",
    ("ProveResult", "rcf_stats"): "Per-tier polynomial solver statistics (`RCFStats`)",
    # ParsedProblem
    ("ParsedProblem", "name"): "Conjecture name from the TPTP `fof(...)` declaration",
    ("ParsedProblem", "goal_clauses"): "Negated conjecture lowered into CNF clauses",
    ("ParsedProblem", "axioms"): "Axioms loaded from `include('Axioms/...')` and inline `cnf`/`fof` axioms",
    ("ParsedProblem", "has_explicit_axioms"): "`True` when the file included or defined explicit axioms",
    ("ParsedProblem", "warnings"): "Non-fatal parser warnings (e.g. missing axiom `include(...)` files)",
    # RCFStats
    ("RCFStats", "queries"): "Total `check_sat` queries received",
    ("RCFStats", "model_hits"): "Queries decided `RCF_SAT` in nanoseconds via cached witness models",
    ("RCFStats", "cache_hits"): "Queries decided via canonical or subset UNSAT cache",
    ("RCFStats", "icp_unsats"): "Queries refuted by exact-rational interval propagation (ICP)",
    ("RCFStats", "sturm_unsats"): "Queries refuted by `poly_mojo` 1D CAD / Sturm root isolation",
    ("RCFStats", "smt_calls"): "Total in-process `z3_mojo` solver invocations",
    ("RCFStats", "smt_unsats"): "Queries refuted by `z3_mojo`",
    ("RCFStats", "smt_sats"): "Queries proved satisfiable by `z3_mojo`",
    ("RCFStats", "smt_unknowns"): "Queries where `z3_mojo` timed out or returned `unknown`",
    ("RCFStats", "cad_ns"): "Cumulative nanoseconds spent in 1D CAD (`univar_cad`)",
    ("RCFStats", "smt_ns"): "Cumulative nanoseconds spent in `z3_mojo`",
    ("RCFStats", "min_ns"): "Cumulative nanoseconds spent in unsat-core minimization",
    # AxiomDef / BoundRecord
    ("AxiomDef", "name"): "Axiom identifier (e.g. `exp_lower_taylor_2_le`)",
    ("AxiomDef", "lits"): "Clause literals of the axiom",
    ("BoundRecord", "name"): "Bound identifier audited by `pixi run test-audit`",
    ("BoundRecord", "fn_sym"): "Target special-function `SymId` (e.g. `SYM_EXP`, `SYM_SIN`)",
    ("BoundRecord", "is_lower"): "`True` for lower bound (`bound <= f(x)`), `False` for upper bound (`f(x) <= bound`)",
    ("BoundRecord", "bound_term"): "Rational/polynomial `TermId` expressing the bound",
    ("BoundRecord", "has_lo"): "`True` if valid domain has a finite lower endpoint",
    ("BoundRecord", "dom_lo"): "Domain lower endpoint (`Float64`)",
    ("BoundRecord", "lo_strict"): "`True` if the lower endpoint is open (`dom_lo < x`)",
    ("BoundRecord", "has_hi"): "`True` if valid domain has a finite upper endpoint",
    ("BoundRecord", "dom_hi"): "Domain upper endpoint (`Float64`)",
    ("BoundRecord", "hi_strict"): "`True` if the upper endpoint is open (`x < dom_hi`)",
    # Clause / Literal / ProofStep
    ("Literal", "negated"): "`True` for negated atom (`~A`), `False` for positive (`A`)",
    ("Literal", "atom"): "Interned `TermId` of the atomic predicate (`<=`, `=`, or `lgen`)",
    ("Clause", "id"): "Unique clause identifier within a prover run",
    ("Clause", "lits"): "Sorted, deduplicated clause literals",
    ("Clause", "is_sos"): "`True` if derived from the negated conjecture (set of support)",
    ("Clause", "distance"): "Search distance used in clause priority weighting",
    ("Clause", "proof_id"): "Index of this clause's derivation step in `MTProof`",
    ("Clause", "origin_name"): "Optional source axiom or conjecture name",
    ("ProofStep", "id"): "Unique `ProofId` for this step",
    ("ProofStep", "rule"): "Inference rule tag (`INF_ASSUME`, `INF_AXIOM`, `INF_RESOLVE`, `INF_DECISION`, ...)",
    ("ProofStep", "conclusion"): "Derived clause literals at this step",
    ("ProofStep", "parents"): "Parent `ProofId`s feeding into this step",
    ("ProofStep", "note"): "Optional rule detail (axiom name, split kind, or decision tier)",
    # TermNode / Subst / MTProof
    ("TermNode", "kind"): "Node tag (`TERM_VAR`, `TERM_RAT`, or `TERM_APP`)",
    ("TermNode", "flags"): "Cached bitflags (groundness, special-function presence, division presence)",
    ("Subst", "map"): "Variable-to-term binding table (`Dict[VarId, TermId]`)",
    ("MTProof", "steps"): "Append-only list of recorded `ProofStep` nodes",
    # SplitStack structs
    ("RestoredClause", "lits"): "Literals of the restored parent clause",
    ("RestoredClause", "labels"): "Active split labels on the restored clause",
    ("RestoredClause", "proof_id"): "Proof step ID in `MTProof`",
    ("RestoredClause", "distance"): "Search priority distance",
    ("RestoredClause", "is_sos"): "`True` if the clause belongs to the set of support",
    ("SplitFrame", "level"): "1-based split level identifier (odd = left branch, even = right branch)",
    ("SplitFrame", "is_right"): "`True` for an even right-branch frame (`enterRight`)",
    ("SplitFrame", "left_lit"): "Literal assumed on the active left branch",
    ("SplitFrame", "right_lits"): "Remaining disjunction pushed when the left branch closes",
    ("SplitFrame", "parent_lits"): "Original unsplit parent clause literals",
    ("SplitFrame", "parent_labels"): "Split labels on the parent clause",
    ("SplitFrame", "parent_proof_id"): "Proof step ID of the parent clause",
    ("SplitFrame", "parent_distance"): "Search priority distance of the parent clause",
    ("SplitFrame", "parent_is_sos"): "`True` if the parent clause belonged to the set of support",
    ("SplitFrame", "leaf_marker_proof_id"): "Proof step ID that closed the paired left branch (for `rightCollapse`)",
    ("SplitFrame", "leaf_marker_labels"): "Split labels of the left-branch refutation",
    ("DeletedClauseEntry", "deleting_labels"): "Split labels of the clause that caused this deletion",
    ("DeletedClauseEntry", "clause"): "Saved lower-level clause to restore if `deleting_labels` is popped",
    ("BacktrackResult", "globally_proved"): "`True` if all open branches are closed (conjecture proved)",
    ("BacktrackResult", "new_right_lits"): "Right-branch clause literals to enqueue next",
    ("BacktrackResult", "learned_neg_left"): "Negated left literal learned as a unit clause (if ground)",
    ("BacktrackResult", "new_labels"): "Split labels for the newly opened right branch",
    ("BacktrackResult", "learn_labels"): "Split labels for the learned negated left literal",
    ("BacktrackResult", "parent_proof_id"): "Proof step ID of the parent split clause",
    ("BacktrackResult", "distance"): "Priority distance for the right-branch clause",
    ("BacktrackResult", "is_sos"): "Set-of-support flag for the right-branch clause",
    ("BacktrackResult", "deleted_levels"): "Split levels popped and invalidated by this backtrack",
    ("BacktrackResult", "restored_parents"): "Lower-level parent clauses to restore to the waiting queue",
    ("UnforcedBacktrackResult", "did_backtrack"): "`True` if an open split frame was popped on exhaustion",
    ("UnforcedBacktrackResult", "popped_levels"): "Split levels invalidated by the unforced backtrack",
    ("UnforcedBacktrackResult", "popped_parent_proof_id"): "Proof ID of the popped split parent (marked no-re-split)",
    ("UnforcedBacktrackResult", "restored_clauses"): "Saved/deleted clauses restored to `waiting`",
    # metitarski_judgment
    ("MetiTarskiEngine", "stage0_given"): "Given-clause budget for fast Tier-0 pass (default `80`)",
    ("MetiTarskiEngine", "stage1_given"): "Given-clause budget for extended Tier-1 pass (default `250`)",
    ("MetiTarskiEngine", "rcf_tlimit_ms"): "Per-query Z3 time cap in ms (default `250`)",
    ("EngineOutcome", "status"): "`ENGINE_PROVED_CHECKED`, `ENGINE_REFUSED_DOMAIN`, `ENGINE_COUNTEREXAMPLE`, `ENGINE_INCOMPLETE`, or `ENGINE_VERIFY_FAILED`",
    ("EngineOutcome", "domain_check"): "Result of the finite-real domain check (`DomainCheckResult`)",
    ("EngineOutcome", "prove_result"): "Underlying `ProveResult` when the prover ran",
    ("EngineOutcome", "recipe"): "Verified `JudgmentRecipe` when `status == ENGINE_PROVED_CHECKED`",
    ("EngineOutcome", "message"): "Human-readable status or refusal message",
    ("DomainContext", "real_skolems"): "Set of 0-ary `SymId` symbols certified finite real",
    ("DomainCheckResult", "status"): "`DOMAIN_OK`, `DOMAIN_MISSING_REAL_GUARD`, or `DOMAIN_EMPTY_GOAL`",
    ("DomainCheckResult", "missing_real_syms"): "Names of symbols missing a finite-real guard",
    ("DomainCheckResult", "reason"): "Human-readable diagnostic message",
    ("JudgmentRecipe", "verified"): "`True` only if every step in the proof cone passed independent replay",
    ("JudgmentRecipe", "evidence_level"): "`EVIDENCE_CHECKED` or `EVIDENCE_UNCHECKED`",
    ("JudgmentRecipe", "ops"): "Topologically ordered replay steps (`List[RecipeOp]`)",
    ("JudgmentRecipe", "dependency_classes"): "Distinct `DEP_*` classes used across the proof cone",
    ("JudgmentRecipe", "external_claims"): "All steps discharged by `z3_mojo` (`List[ExternalClaimRecord]`)",
    ("JudgmentRecipe", "failure_reason"): "Reason verification failed (empty when `verified == True`)",
    ("RecipeOp", "op"): "Replay operation tag (`OP_ASSUME`, `OP_AUDITED_BOUND`, `OP_RESOLVE`, `OP_RCF_NATIVE`, `OP_RCF_EXTERNAL_CLAIM`, ...)",
    ("RecipeOp", "step_id"): "Corresponding `ProofId` in `MTProof`",
    ("RecipeOp", "parent_ids"): "Parent `ProofId`s",
    ("RecipeOp", "conclusion"): "Verified clause literals",
    ("RecipeOp", "dep_class"): "`DEP_CORE`, `DEP_THEOREM`, `DEP_PROFILE_AXIOM`, or `DEP_EXTERNAL`",
    ("RecipeOp", "note"): "Optional rule or axiom note",
    ("ExternalClaimRecord", "decider"): "External decider identifier (e.g. `z3_mojo:qfnra-nlsat`)",
    ("ExternalClaimRecord", "step_id"): "Proof step ID in `MTProof`",
    ("ExternalClaimRecord", "formula_summary"): "Formatted summary of the algebraic system sent to Z3",
    ("EngineDescriptorInfo", "name"): "Engine identifier (`\"metitarski\"`)",
    ("EngineDescriptorInfo", "version"): "Engine bridge version string",
    ("EngineDescriptorInfo", "capabilities"): "Supported engine capabilities (`[\"PROVE\", \"DECIDE\"]`)",
}

STRUCT_DOCS: dict[str, str] = {
    "ProverConfig": "Tuning options for `Prover` (clause limits, RCF timeouts, axiom tier, splitting, and counterexample search).",
    "ValidatedProverConfig": "A `ProverConfig` whose operational limits passed `validate_prover_config`; use it for checked `Prover` and `Solver` construction.",
    "ConfigInvalidLimit": "An integer configuration limit below its permitted minimum.",
    "ConfigInvalidAxiomTier": "An axiom tier other than the supported values `0` and `1`.",
    "ConfigInvalidMaxWeight": "A negative or NaN waiting-clause weight.",
    "ConfigError": "Closed set of configuration validation failures returned by `validate_prover_config`.",
    "TPTPSourceLocation": "Byte offset and one-based line/column position in TPTP source text.",
    "TPTPUnexpectedCharacter": "A character outside the TPTP lexer alphabet, with its source location.",
    "TPTPUnterminatedComment": "An unterminated block comment, with its opening source location.",
    "TPTPUnterminatedString": "An unterminated quoted string, with its opening source location.",
    "TPTPParserFailure": "A grammar or formula-lowering failure; source-location migration for this variant is pending.",
    "TPTPError": "Closed set of checked TPTP lexer and parser failures.",
    "ProveResult": "Outcome and statistics returned by `prove(...)`, `Solver.prove(...)`, `Prover.prove(...)`, and `prove_staged(...)`.",
    "Prover": "Low-level iterative resolution, paramodulation, splitting, and RCF saturation prover.",
    "RCFStats": "Per-tier query and timing counters collected by `RCFEngine`.",
    "RCFEngine": (
        "In-process polynomial solver moving from fast exact checks to Z3 only when needed:\n\n"
        "- **Tier 0:** Cached witness models (`ModelHistory`) and canonical/subset UNSAT cache\n"
        "- **Tier 1:** Exact-rational linear and sum-of-squares interval propagation (ICP) plus box-interior probing\n"
        "- **Tier 1.5:** Complete exact 1D CAD via `poly_mojo` and branch-and-prune multivariate ICP\n"
        "- **Tier 2/3:** In-process `z3_mojo` (`libz3` `qfnra-nlsat`, `QF_NRA`, `NRA`)\n\n"
        "`RCFEngine` is deliberately move-only: each instance owns mutable query caches and an independent Z3 backend. "
        "Z3 handle copies share their reference-counted context; engine instances never implicitly copy or share that mutable state."
    ),
    "AxiomDef": "A named CNF axiom clause passed to `Prover` or returned by `auto_include_axioms` / `Axiom` / `LowerBoundAxiom`.",
    "EngineOutcome": "Structured result returned by `MetiTarskiEngine.prove_checked(...)`.",
    "EngineDescriptorInfo": "Static metadata describing `MetiTarskiEngine`.",
    "DomainContext": "Tracks which variables and Skolem constants are explicitly certified finite real (`real(x)`) before proving.",
    "DomainCheckResult": "Outcome of `classify_scalar_domain(...)` listing any symbols missing a finite-real guard.",
    "MTProof": "Compact refutation proof DAG recorded during saturation.",
}

METHOD_DOCS: dict[tuple[str, str], str] = {
    # Prover / TPTP / TermArena / Clause / MTProof
    ("ProverConfig", "__init__"): "Construct a prover configuration with explicit or default limits.",
    ("ValidatedProverConfig", "config"): "Return a copy of the checked configuration.",
    ("ProveResult", "is_proved"): "Return `True` iff `status == STATUS_PROVED`.",
    ("ProveResult", "is_counterexample"): "Return `True` iff `status == STATUS_COUNTEREXAMPLE`.",
    ("Prover", "__init__"): "Create from validated limits; the raw-config overload validates and raises until the next major API revision.",
    ("Subst", "__init__"): "Create an empty variable substitution.",
    ("Subst", "is_empty"): "Return `True` if no variables are bound.",
    ("Subst", "get"): "Look up the `TermId` bound to variable `v`, or `None`.",
    ("Subst", "bind"): "Bind variable `v` to term `t`.",
    ("Subst", "clear"): "Remove all variable bindings.",
    ("TermArena", "__init__"): "Create a fresh arena pre-populated with all built-in `SYM_*` symbols.",
    ("TermArena", "is_skolem_sym"): "Return `True` if `sym` was registered as a Skolem constant.",
    ("TermArena", "mk_var_named"): "Intern a named variable term in one step.",
    ("TermArena", "mk_int"): "Intern an exact integer constant term.",
    ("TermArena", "mk_frac"): "Intern an exact rational fraction `num / den`.",
    ("TermArena", "mk_const"): "Intern a 0-ary constant application for `sym`.",
    ("TermArena", "mk_unary"): "Intern a 1-argument application `sym(a)`.",
    ("TermArena", "mk_binary"): "Intern a 2-argument application `sym(a, b)`.",
    ("TermArena", "mk_ternary"): "Intern a 3-argument application `sym(a, b, c)`.",
    ("TermArena", "is_var"): "Return `True` if `tid` is a variable.",
    ("TermArena", "is_rat"): "Return `True` if `tid` is an exact rational constant.",
    ("TermArena", "is_app"): "Return `True` if `tid` is a function or predicate application.",
    ("TermArena", "is_ground"): "Return `True` if `tid` contains no free variables.",
    ("TermArena", "has_special"): "Return `True` if `tid` contains any special-function symbol.",
    ("TermArena", "has_div"): "Return `True` if `tid` contains a division operator.",
    ("TermArena", "rat_value"): "Return the exact `Rational` value of a rational constant term.",
    ("TermArena", "arg"): "Return the `idx`-th argument `TermId` of an application term.",
    ("TermArena", "args_of"): "Return all argument `TermId`s of an application term.",
    ("Literal", "negate"): "Return the negated copy of this literal.",
    ("Literal", "__eq__"): "Exact structural equality of sign and atom `TermId`.",
    ("Literal", "__ne__"): "Negation of `__eq__`.",
    ("Literal", "key_lt"): "Canonical ordering key used when sorting clause literals.",
    ("Literal", "is_ground"): "Return `True` if the literal's atom contains no free variables.",
    ("Clause", "__init__"): "Construct a clause from literals, split labels, and proof metadata.",
    ("Clause", "is_empty"): "Return `True` if this is the empty clause (`$false`).",
    ("Clause", "is_unit"): "Return `True` if this clause has exactly one literal.",
    ("Clause", "is_ground"): "Return `True` if every literal in this clause is ground.",
    ("Clause", "is_algebraic"): "Return `True` if every literal is a ground polynomial inequality/equality.",
    ("Clause", "symbol_count"): "Total term-node size across all literals in this clause.",
    ("Clause", "canonical_key"): "Stable string key for deduplicating clauses.",
    ("Clause", "format"): "Format this clause into a readable string.",
    ("MTProof", "__init__"): "Create an empty append-only proof DAG.",
    ("MTProof", "record"): "Append a proof step and return its assigned `ProofId`.",
    # RCF / SplitStack / Rewrite / UnitStore
    ("RCFStats", "__init__"): "Create a zero-initialized `RCFStats` counter block.",
    ("RCFEngine", "__init__"): "Create an in-process RCF solver with per-query Z3 limits and cache sizes.",
    ("SplitStack", "__init__"): "Create an empty case-splitting stack bounded by `max_depth`.",
    ("SplitStack", "depth"): "Return the current number of active split frames.",
    ("SplitStack", "can_split"): "Return `True` if `depth() < max_depth`.",
    ("SplitStack", "is_deleted"): "Return `True` if any label in `labels` belongs to a popped branch.",
    ("SplitStack", "has_active_left_lit"): "Return `True` if `lit` is already assumed on an active left branch.",
    ("RewriteSet", "__init__"): "Create an empty unit-demodulation rewrite index.",
    ("RewriteSet", "purge_deleted"): "Remove rewrite rules whose split labels were popped.",
    ("UnitStore", "__init__"): "Create an empty ground/non-ground unit literal index.",
    ("UnitStore", "add"): "Insert a unit literal with its proof ID and split labels.",
    ("UnitStore", "purge_deleted"): "Remove unit entries whose split labels were popped.",
    # metitarski_judgment
    ("EngineDescriptorInfo", "__init__"): "Construct default metadata for `MetiTarskiEngine`.",
    ("EngineOutcome", "is_checked"): "Return `True` iff `status == ENGINE_PROVED_CHECKED` and the recipe passed replay.",
    ("MetiTarskiEngine", "__init__"): "Create a checked proving engine with Tier-0/Tier-1 budgets and RCF time cap.",
    ("MetiTarskiEngine", "descriptor"): "Return static `EngineDescriptorInfo` for this engine.",
    ("DomainContext", "__init__"): "Create an empty finite-real domain context.",
    ("DomainContext", "declare_real_sym"): "Certify a 0-ary `SymId` directly as finite real.",
    ("DomainContext", "is_real"): "Return `True` if `sym` is certified finite real in this context.",
    ("DomainCheckResult", "is_ok"): "Return `True` iff `status == DOMAIN_OK`.",
    ("JudgmentRecipe", "has_external_claims"): "Return `True` if any step in the verified cone relied on `z3_mojo`.",
    ("JudgmentRecipe", "has_dependency_class"): "Return `True` if `cls` appears in `dependency_classes`.",
}

# Plain data structs whose field table already documents every constructor parameter.
HIDE_DATA_INIT = {
    "ProveResult",
    "ParsedProblem",
    "ProofStep",
    "RestoredClause",
    "DeletedClauseEntry",
    "SplitFrame",
    "BacktrackResult",
    "UnforcedBacktrackResult",
    "EngineOutcome",
    "DomainCheckResult",
    "JudgmentRecipe",
}

SNIPPETS: dict[str, str] = {
    "Context": """\
var ctx = Context()
var x = Real("x", ctx)
assert_true(prove(exp(x) >= 1 + x).is_proved())""",
    "Solver": """\
var ctx = Context()
var x = Real("x", ctx)
var s = Solver(ctx)
s.assume(x >= 0)
assert_true(s.prove(sin(x) <= x).is_proved())
s.push()
s.add(x <= 1)
assert_true(s.prove(exp(x - x**2) <= 1 + x).is_proved())
s.pop()""",
    "Func": """\
var ctx = Context()
var f = Function("f", ctx)
var u = AxiomVar("u", ctx)
var x = Real("x", ctx)
var s = Solver(ctx)
s.add_lower_bound("f_lb", f(u), u**2 + 1)
assert_true(s.prove(f(x) > 0).is_proved())""",
    "Prover": """\
var arena = TermArena()
var parsed = parse_tptp_conjecture(
    arena,
    "fof(exp_lb, conjecture, ! [X] : (exp(X) >= 1 + X)).",
)
var checked = validate_prover_config(ProverConfig(max_given=100))
if case .Some(config) = checked^.to_optional():
    var prover = Prover(config)
    var res = prover.prove(arena, parsed[1])
    assert_true(res.is_proved())""",
    "RCFEngine": """\
var ctx = Context()
var x = Real("x", ctx)
var rcf = RCFEngine()
assert_equal(check_sat(rcf, [Eq(x**2, 2), x > 0, x**2 >= 3]), RCF_UNSAT)
assert_equal(rcf.stats.smt_calls, 0)""",
    "MetiTarskiEngine": """\
var ctx = Context()
var x = Real("x", ctx)
var outcome = MetiTarskiEngine().prove_checked(cos(x) - 1 + x**2 / 2 >= 0, real_vars=[x])
assert_true(outcome.is_checked())""",
}


def _render_struct_compact(
    st: StructItem,
    anchors: AnchorTracker,
    snippet: str | None = None,
    show_fields: bool = True,
    featured_methods: set[str] | None = None,
) -> list[str]:
    """Render a struct with a crisp summary, optional example, field table, and compact method table."""
    sid = anchors.claim(st.name)
    doc = STRUCT_DOCS.get(st.name) or _clean_doc(st.doc)
    out = [
        f"### `{st.name}` {{ #{sid} .api-name }}",
        "",
    ]
    if doc:
        out.extend([doc, ""])
    if snippet:
        out.extend(["```mojo", snippet.strip(), "```", ""])

    if show_fields and st.fields:
        out.extend(
            [
                "| Field | Type | Meaning |",
                "|---|---|---|",
            ]
        )
        for fld in st.fields:
            t_esc = fld.type_str.replace("|", "\\|")
            note = _one_line(fld.doc) if fld.doc else FIELD_DOCS.get((st.name, fld.name), "—")
            out.append(f"| `{fld.name}` | `{t_esc}` | {note} |")
        out.append("")

    # Group overloaded methods while preserving declaration order.
    grouped: dict[str, list[FuncItem]] = {}
    for m in st.methods:
        grouped.setdefault(m.name, []).append(m)

    if grouped:
        # Render featured methods as signature cards first if requested, then a clean table of all methods.
        if featured_methods:
            for mname, items in grouped.items():
                if mname not in featured_methods:
                    continue
                out.extend(_render_grouped_fn_card(f"{st.name}.{mname}", items, anchors, heading_level=4))

        table_items = [
            (mname, items)
            for mname, items in grouped.items()
            if not (featured_methods and mname in featured_methods)
            and not (mname == "__init__" and st.name in HIDE_DATA_INIT)
        ]
        if table_items:
            out.extend(
                [
                    "| Method | Signature | Description |",
                    "|---|---|---|",
                ]
            )
            for mname, items in table_items:
                primary = items[0]
                sig_c = _compact_sig(primary.signature)
                desc = _one_line(primary.doc) if primary.doc else METHOD_DOCS.get((st.name, mname), "—")
                if len(items) > 1:
                    desc += f" *(+{len(items) - 1} overload{'s' if len(items) > 2 else ''})*"
                out.append(f"| `{mname}` | `{sig_c}` | {desc} |")
            out.append("")

            # Collapse multi-overload full signatures cleanly when useful.
            multi = [(mname, items) for mname, items in table_items if len(items) > 1]
            if multi:
                out.extend(
                    [
                        '<details class="api-overloads" markdown="1">',
                        f"<summary>All overloaded signatures on `{st.name}` ({sum(len(v) for _, v in multi)} signatures)</summary>",
                        "",
                        "```mojo",
                    ]
                )
                for _, items in multi:
                    for it in items:
                        out.append(it.signature)
                out.extend(["```", "", "</details>", ""])

    return out


def _render_grouped_fn_card(
    display_name: str,
    items: list[FuncItem],
    anchors: AnchorTracker,
    heading_level: int = 3,
    snippet: str | None = None,
) -> list[str]:
    """Render a function (with all its overloads collapsed cleanly into one entry)."""
    fid = anchors.claim(display_name)
    hashes = "#" * heading_level
    primary = items[0]
    out = [
        f"{hashes} `{display_name}` {{ #{fid} .api-name }}",
        "",
        '<div class="api-signature" markdown="1">',
        "",
        "```mojo",
        primary.signature,
        "```",
        "",
        "</div>",
        "",
    ]
    if primary.doc:
        out.extend([_clean_doc(primary.doc), ""])
    if snippet:
        out.extend(["```mojo", snippet.strip(), "```", ""])
    if len(items) > 1:
        out.extend(
            [
                '<details class="api-overloads" markdown="1">',
                f"<summary>{len(items) - 1} additional overload{'s' if len(items) > 2 else ''}</summary>",
                "",
                "```mojo",
            ]
        )
        for extra in items[1:]:
            out.append(extra.signature)
        out.extend(["```", "", "</details>", ""])
    return out


def _group_functions(funcs: list[FuncItem]) -> dict[str, list[FuncItem]]:
    grouped: dict[str, list[FuncItem]] = {}
    for fn in funcs:
        grouped.setdefault(fn.name, []).append(fn)
    return grouped


def _render_fn_table(
    names: list[str],
    grouped: dict[str, list[FuncItem]],
    extra_notes: dict[str, str] | None = None,
) -> list[str]:
    """Render a compact lookup table of top-level functions (grouping overloads into one row)."""
    out = [
        "| Function | Signature | Description |",
        "|---|---|---|",
    ]
    for name in names:
        items = grouped.get(name)
        if not items:
            continue
        primary = items[0]
        sig_c = _compact_sig(primary.signature)
        desc = (extra_notes or {}).get(name) or _one_line(primary.doc)
        if len(items) > 1 and not (extra_notes and name in extra_notes):
            desc += f" *(+{len(items) - 1} overload{'s' if len(items) > 2 else ''})*"
        out.append(f"| `{name}` | `{sig_c}` | {desc} |")
    out.append("")
    return out


def _render_consts_table(
    consts: list[ConstItem],
    title: str,
    anchors: AnchorTracker,
    notes: dict[str, str] | None = None,
) -> list[str]:
    if not consts:
        return []
    aid = anchors.claim(title)
    out = [
        f"## {title} {{ #{aid} }}",
        "",
    ]
    if notes:
        out.extend(["| Constant | Value | Meaning |", "|---|---|---|"])
        for c in consts:
            val = c.decl.split("=", 1)[1].strip() if "=" in c.decl else c.decl
            out.append(f"| `{c.name}` | `{val}` | {notes.get(c.name, '—')} |")
    else:
        out.extend(["| Constant | Definition |", "|---|---|"])
        for c in consts:
            decl_esc = c.decl.replace("|", "\\|")
            out.append(f"| `{c.name}` | `{decl_esc}` |")
    out.append("")
    return out


# ---------------------------------------------------------------------------
# Page 1: High-Level Mojo API (reference/mojo-api.md)
# ---------------------------------------------------------------------------


def generate_mojo_api() -> str:
    api_m = parse_mojo_file(SRC_MT / "api.mojo")
    structs = {s.name: s for s in api_m.structs}
    funcs = _group_functions(api_m.functions)
    anchors = AnchorTracker()

    lines = [
        "<!-- Generated by scripts/gen_docs.py from src/metitarski/api.mojo. Do not edit manually. -->",
        "",
        "# High-Level Mojo API Reference",
        "",
        "Everything on this page is exported directly from `metitarski` (`from metitarski import ...`). Start here for writing and proving inequalities in Mojo without TPTP strings.",
        "",
        "## Quick lookup { #quick-lookup }",
        "",
        "| What you want to do | Symbols |",
        "|---|---|",
        "| **Create a context & variables** | [`Context`](#context), [`Real`](#variables-and-constants), [`Reals`](#variables-and-constants), [`ExistsReal`](#variables-and-constants) |",
        "| **Exact constants** | [`RealVal`](#variables-and-constants) (`Int`, `Integer`, `Rational`, `\"3.15\"`), [`RatVal`](#variables-and-constants), [`pi`](#variables-and-constants) |",
        "| **Expressions & formulas** | [`Expr`](#expr) (`between`, `eq`, `ne`, `term_id`), [`Formula`](#formula) (`to_clauses`) |",
        "| **Prove or refute claims** | [`prove`](#prove), [`Solver`](#solver), [`refute`](#refute), [`format_proof`](#format_proof) |",
        "| **Special functions** | [`exp`, `ln`, `log`, `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh`, `sqrt`, `cbrt`, `nthrt`, `Abs`, `Min`, `Max`](#special-functions) |",
        "| **Comparisons & logic** | [`<=`, `<`, `>=`, `>`, `Eq`, `Ne`, `Le`, `Lt`, `Ge`, `Gt`, `And`, `Or`, `Not`, `Implies`, `Iff`](#comparisons-and-logic) |",
        "| **Custom functions & axioms** | [`Function`](#function), [`Func`](#func), [`AxiomVar`](#user-functions-and-axioms), [`LowerBoundAxiom`](#lowerboundaxiom), [`UpperBoundAxiom`](#upperboundaxiom), [`Axiom`](#axiom) |",
        "| **Direct polynomial RCF checks** | [`check_sat`](#check_sat), [`build_goal_clauses`](#build_goal_clauses) |",
        "",
        "## Operators & conventions { #operators }",
        "",
        "- **`Expr` arithmetic:** `+`, `-`, `*`, `/`, `**`, unary `-` and `+`. Accepts `Expr`, `Int`, `apn_mojo.Integer`, and `apn_mojo.Rational` on either side (`1 + x`, `x**2 / 2`).",
        "- **`Expr` comparisons:** `<=`, `<`, `>=`, `>` return a `Formula` (put `Expr` on the left, e.g. `x >= 0`, or use `Le(0, x)` / `Lt(0, x)` when a literal is on the left). Use `Eq(a, b)` / `a.eq(b)` and `Ne(a, b)` / `a.ne(b)` for logical equality (`==` stays structural handle identity).",
        "- **`Formula` connectives:** `~f` (not), `f & g` (and), `f | g` (or), plus `And(...)`, `Or(...)`, `Implies(p, q)`, `Iff(a, b)`.",
        "- **Formatting:** Both `Expr` and `Formula` implement `Writable` (`print(exp(x) >= 1 + x)`).",
        "",
        "```mojo",
        "from std.testing import assert_true",
        "from metitarski import Context, Real, exp, sin, prove",
        "",
        "var ctx = Context()",
        "var x = Real(\"x\", ctx)",
        "assert_true(prove(exp(x) >= 1 + x).is_proved())",
        "assert_true(prove(sin(x) <= x, assume=[x >= 0]).is_proved())",
        "```",
        "",
    ]

    # Section 1: Core types
    lines.extend([f"## Core types {{ #{anchors.claim('core-types')} }}", ""])
    for name in ("Context", "Solver", "Expr", "Formula", "Func"):
        if name in structs:
            lines.extend(_render_struct_compact(structs[name], anchors, snippet=SNIPPETS.get(name), show_fields=False))

    # Section 2: Variables & exact constants
    lines.extend([f"## Variables & exact constants {{ #{anchors.claim('variables-and-constants')} }}", ""])
    lines.extend(
        _render_fn_table(
            ["Real", "Reals", "ExistsReal", "RealVal", "RatVal", "pi", "AxiomVar", "AxiomVars"],
            funcs,
            extra_notes={
                "RealVal": "Exact constant from `Int`, `Integer`, `Rational`, or decimal/fraction `String` (e.g. `\"3.15\"`, `\".1\"`, `\"22/7\"`, `\"-1e-5\"`)",
            },
        )
    )

    # Section 3: Proving, RCF & proof output
    lines.extend([f"## Proving, RCF & proof output {{ #{anchors.claim('proving-and-rcf')} }}", ""])
    for name in ("prove", "check_sat", "refute", "format_proof", "build_goal_clauses"):
        if name in funcs:
            lines.extend(_render_grouped_fn_card(name, funcs[name], anchors, heading_level=3))

    # Section 4: Special functions (single scannable table!)
    lines.extend([f"## Special functions {{ #{anchors.claim('special-functions')} }}", ""])
    lines.extend(
        [
            "All special functions take and return `Expr` handles bound to the same `Context`.",
            "",
            "| Function | Signature | Notes |",
            "|---|---|---|",
            "| `exp` | `exp(x: Expr) -> Expr` | Exponential $e^x$ |",
            "| `ln` | `ln(x: Expr) -> Expr` | Natural logarithm $\\ln(x)$ (domain $x > 0$) |",
            "| `log` | `log(x: Expr) -> Expr` | Base-10 logarithm $\\log_{10}(x)$ (use `ln` for natural log) |",
            "| `sin`, `cos`, `tan` | `sin(x: Expr) -> Expr` | Trigonometric functions (radians) |",
            "| `arcsin`, `arccos`, `arctan` | `arctan(x: Expr) -> Expr` | Inverse trigonometric functions |",
            "| `sinh`, `cosh`, `tanh` | `cosh(x: Expr) -> Expr` | Hyperbolic functions |",
            "| `sqrt`, `cbrt` | `sqrt(x: Expr) -> Expr` | Square root ($x \\ge 0$) and real cube root |",
            "| `nthrt` | `nthrt(n, x) raises -> Expr` | Principal $n$-th root (`n` is `Int` or `Expr`) |",
            "| `Abs` | `Abs(x: Expr) -> Expr` | Absolute value $|x|$ (capitalized to avoid shadowing Mojo `abs`) |",
            "| `Min`, `Max` | `Min(a, b) raises -> Expr` | Minimum / maximum; accepts `Expr`, `Int`, `Integer`, or `Rational` on either side |",
            "",
        ]
    )

    # Section 5: Comparisons & logical connectives
    lines.extend([f"## Comparisons & logic {{ #{anchors.claim('comparisons-and-logic')} }}", ""])
    lines.extend(
        _render_fn_table(
            ["Eq", "Ne", "Le", "Lt", "Ge", "Gt", "Not", "And", "Or", "Implies", "Iff"],
            funcs,
            extra_notes={
                "Eq": "Logical equality `lhs = rhs` (accepts `Expr`, `Int`, `Integer`, `Rational` on either side)",
                "Ne": "Logical disequality `lhs != rhs` (accepts `Expr`, `Int`, `Integer`, `Rational` on either side)",
                "Le": "Inequality `lhs <= rhs` (accepts `Int` or `Rational` on either side, e.g. `Le(0, x)`)",
                "Lt": "Strict inequality `lhs < rhs` (accepts `Int` or `Rational` on either side, e.g. `Lt(0, x)`)",
                "Ge": "Inequality `lhs >= rhs` (accepts `Int` or `Rational` on either side)",
                "Gt": "Strict inequality `lhs > rhs` (accepts `Int` or `Rational` on either side)",
                "And": "Conjunction of 1+ positional formulas `And(a, b, c, ...)` or a `List[Formula]`",
                "Or": "Disjunction of 1+ positional formulas `Or(a, b, c, ...)` or a `List[Formula]`",
            },
        )
    )

    # Section 6: User functions & axioms
    lines.extend([f"## User functions & axioms {{ #{anchors.claim('user-functions-and-axioms')} }}", ""])
    for name in ("Function", "LowerBoundAxiom", "UpperBoundAxiom", "Axiom"):
        if name in funcs:
            lines.extend(_render_grouped_fn_card(name, funcs[name], anchors, heading_level=3))

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Page 2: Prover, TPTP & Term Arena (reference/prover-api.md)
# ---------------------------------------------------------------------------


def generate_prover_api() -> str:
    prover_m = parse_mojo_file(SRC_MT / "prover.mojo")
    config_m = parse_mojo_file(SRC_MT / "prover_config.mojo")
    result_m = parse_mojo_file(SRC_MT / "prove_result.mojo")
    tptp_m = parse_mojo_file(SRC_MT / "tptp.mojo")
    smt2_m = parse_mojo_file(SRC_MT / "smt2.mojo")
    formula_m = parse_mojo_file(SRC_MT / "formula.mojo")
    term_m = parse_mojo_file(SRC_MT / "term.mojo")
    clause_m = parse_mojo_file(SRC_MT / "clause.mojo")

    anchors = AnchorTracker()
    lines = [
        "<!-- Generated by scripts/gen_docs.py from src/metitarski/*.mojo. Do not edit manually. -->",
        "",
        "# Prover, TPTP & Term Arena Reference",
        "",
        "Low-level prover configuration, TPTP parsers, hash-consed `TermArena`, clauses, and `MTProof` DAGs (`from metitarski import ...`). For the everyday expression and `Solver` API, see [High-Level Mojo API](mojo-api.md).",
        "",
        "## Quick lookup { #quick-lookup }",
        "",
        "| Area | Key types & functions |",
        "|---|---|",
        "| **Prover & config** | [`ProverConfig`](#proverconfig), [`ValidatedProverConfig`](#validatedproverconfig), [`validate_prover_config`](#validate_prover_config), [`ProveResult`](#proveresult), [`Prover`](#prover), [`prove_staged`](#prove_staged) |",
        "| **TPTP parsing** | [`parse_tptp_conjecture`](#parse_tptp_conjecture), [`parse_tptp_conjecture_checked`](#parse_tptp_conjecture_checked), [`parse_tptp_file`](#parse_tptp_file), [`TPTPError`](#tptperror), [`ParsedProblem`](#parsedproblem) |",
        "| **Terms & clauses** | [`TermArena`](#termarena), [`Literal`](#literal), [`Clause`](#clause), [`MTProof`](#mtproof), [`ProofStep`](#proofstep) |",
        "| **Constants** | [`STATUS_*`](#status-and-inference-constants), [`INF_*`](#status-and-inference-constants), [`SYM_*`](#built-in-symbol-ids) |",
        "",
    ]

    # Section 1: Prover & Configuration
    lines.extend([f"## Prover & configuration {{ #{anchors.claim('prover-and-configuration')} }}", ""])
    for st in config_m.structs + result_m.structs + prover_m.structs:
        featured = {"prove"} if st.name == "Prover" else None
        show_f = st.name not in {"Prover", "ValidatedProverConfig"}
        lines.extend(_render_struct_compact(st, anchors, snippet=SNIPPETS.get(st.name), show_fields=show_f, featured_methods=featured))
    for name, items in _group_functions(config_m.functions + prover_m.functions).items():
        if not name.startswith("_"):
            lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))

    # Section 2: TPTP & SMT-LIB2 Parsing
    lines.extend([f"## TPTP parsing {{ #{anchors.claim('tptp-parsing')} }}", ""])
    for st in formula_m.structs:
        if st.name == "ParsedProblem":
            lines.extend(_render_struct_compact(st, anchors))
    for st in tptp_m.structs:
        lines.extend(_render_struct_compact(st, anchors))
    for name, items in _group_functions(tptp_m.functions + smt2_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))

    # Section 3: Term Arena & Symbols
    lines.extend([f"## Term arena & symbols {{ #{anchors.claim('term-arena-and-symbols')} }}", ""])
    for st in term_m.structs:
        show_f = st.name != "TermArena"  # Internal arena vectors aren't useful to end users.
        lines.extend(_render_struct_compact(st, anchors, show_fields=show_f))
    if term_m.functions:
        tfuncs = _group_functions(term_m.functions)
        lines.extend(_render_fn_table(list(tfuncs.keys()), tfuncs))

    # Section 4: Clauses & Proof DAGs
    lines.extend([f"## Clauses & proof DAGs {{ #{anchors.claim('clauses-and-proof-dags')} }}", ""])
    for st in clause_m.structs:
        lines.extend(_render_struct_compact(st, anchors))
    if clause_m.functions:
        cfuncs = _group_functions(clause_m.functions)
        lines.extend(_render_fn_table(list(cfuncs.keys()), cfuncs))

    # Section 5: Constants
    status_notes = {
        "STATUS_PROVED": "Refutation found (`$false` derived)",
        "STATUS_EXHAUSTED": "Waiting queue emptied without finding a refutation",
        "STATUS_LIMIT": "Stopped by `max_given`, `max_clauses`, or `time_limit_ms`",
        "STATUS_COUNTEREXAMPLE": "Pre-flight sampling found a strict numerical counterexample",
        "ProofId": "Integer index of a `ProofStep` inside `MTProof`",
        "ClauseId": "Unique integer identifier of a `Clause` within a prover run",
        "NO_PROOF": "Sentinel `ProofId` meaning no proof step is attached",
        "INF_AXIOM": "Special-function or user-supplied axiom clause",
        "INF_ASSUME": "Negated conjecture assumption clause",
        "INF_ARITH": "Guarded rational arithmetic simplification",
        "INF_DECISION": "Algebraic RCF decision step (ICP, 1D CAD, or Z3)",
        "INF_SPLIT": "Product, equality, square, or quotient split",
        "INF_CASE_SPLIT": "`SplitStack` left/right branch or learned negation",
        "INF_SUBST": "Ordered binary factoring",
        "INF_RESOLVE": "Ordered binary resolution",
        "INF_REFL": "Reflexivity resolution on `t != t`",
        "INF_EQUALITY": "Ordered paramodulation or unit demodulation",
    }
    status_consts = result_m.consts + [c for c in clause_m.consts if c.name.startswith("INF_") or c.name in ("ProofId", "ClauseId", "NO_PROOF")]
    lines.extend(_render_consts_table(status_consts, "Status and inference constants", anchors, notes=status_notes))
    sym_consts = [c for c in term_m.consts if c.name.startswith("SYM_") or c.name in ("TermId", "SymId", "VarId", "NO_TERM")]
    lines.extend(_render_consts_table(sym_consts, "Built-in symbol IDs", anchors))

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Page 3: RCF Engine, Splitting & Axioms (reference/rcf-and-axioms.md)
# ---------------------------------------------------------------------------


def generate_rcf_and_axioms() -> str:
    rcf_m = parse_mojo_file(SRC_MT / "rcf.mojo")
    cad_m = parse_mojo_file(SRC_MT / "univar_cad.mojo")
    split_m = parse_mojo_file(SRC_MT / "split_stack.mojo")
    ax_m = parse_mojo_file(SRC_MT / "axioms.mojo")
    ref_m = parse_mojo_file(SRC_MT / "refute.mojo")
    rew_m = parse_mojo_file(SRC_MT / "rewrite.mojo")
    kbo_m = parse_mojo_file(SRC_MT / "kbo.mojo")

    anchors = AnchorTracker()
    lines = [
        "<!-- Generated by scripts/gen_docs.py from src/metitarski/*.mojo. Do not edit manually. -->",
        "",
        "# RCF Engine, Splitting & Axioms Reference",
        "",
        "Direct access to the 4-tier in-memory polynomial solver (`RCFEngine`), 1D Descartes CAD (`univar_cad`), `SplitStack` backtracking, special-function bound library, counterexample sampler, and KBO ordering (`from metitarski import ...`).",
        "",
        "## Quick lookup { #quick-lookup }",
        "",
        "| Component | Symbols |",
        "|---|---|",
        "| **In-memory RCF solver** | [`RCFEngine`](#rcfengine), [`RCFStats`](#rcfstats), [`RCF_SAT` / `RCF_UNSAT` / `RCF_UNKNOWN`](#rcf-status-constants) |",
        "| **1D CAD & nonlinear ICP** | [`decide_univariate_rcf`](#decide_univariate_rcf), [`check_univar_poly_unsat_on_box`](#check_univar_poly_unsat_on_box), [`bap_multivar_icp`](#bap_multivar_icp) |",
        "| **Case splitting** | [`SplitStack`](#splitstack), [`SplitFrame`](#splitframe), [`BacktrackResult`](#backtrackresult) |",
        "| **Special-function bounds** | [`AxiomDef`](#axiomdef), [`BoundRecord`](#boundrecord), [`auto_include_axioms`](#auto_include_axioms), [`collect_all_audit_bounds`](#collect_all_audit_bounds) |",
        "| **Counterexample search** | [`preflight_refute`](#preflight_refute) |",
        "| **Rewriting & ordering** | [`RewriteSet`](#rewriteset), [`UnitStore`](#unitstore), [`kbo_compare`](#kbo_compare), [`select_maximal_literals`](#select_maximal_literals) |",
        "",
    ]

    # 1. RCF Engine
    lines.extend([f"## RCF engine & stats {{ #{anchors.claim('rcf-engine-and-stats')} }}", ""])
    for st in rcf_m.structs:
        show_f = st.name == "RCFStats"
        featured = {"check_sat", "algebraic_literal_deletion"} if st.name == "RCFEngine" else None
        lines.extend(_render_struct_compact(st, anchors, snippet=SNIPPETS.get(st.name), show_fields=show_f, featured_methods=featured))
    for name, items in _group_functions(rcf_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))
    rcf_notes = {
        "RCF_SAT": "Polynomial system is satisfiable over the reals",
        "RCF_UNSAT": "Polynomial system is unsatisfiable over the reals",
        "RCF_UNKNOWN": "Undecided within the per-query resource or time limit",
    }
    lines.extend(_render_consts_table(rcf_m.consts, "RCF status constants", anchors, notes=rcf_notes))

    # 2. 1D CAD & BAP ICP
    lines.extend([f"## 1D CAD & branch-and-prune ICP {{ #{anchors.claim('1d-cad-and-bap-icp')} }}", ""])
    lines.extend(["Imported from `metitarski.univar_cad`.", ""])
    for name, items in _group_functions(cad_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))
    lines.extend(_render_consts_table(cad_m.consts, "CAD status constants", anchors))

    # 3. SplitStack
    lines.extend([f"## SplitStack backtracking {{ #{anchors.claim('splitstack-backtracking')} }}", ""])
    for st in split_m.structs:
        show_f = st.name != "SplitStack"
        lines.extend(_render_struct_compact(st, anchors, show_fields=show_f))
    if split_m.functions:
        sfuncs = _group_functions(split_m.functions)
        lines.extend(
            _render_fn_table(
                list(sfuncs.keys()),
                sfuncs,
                extra_notes={
                    "labels_contains": "Return `True` if split level `lvl` appears in `labels`.",
                    "labels_remove": "Return a copy of `labels` with split level `lvl` removed.",
                    "labels_has_deleted": "Return `True` if any level in `labels` is marked deleted.",
                },
            )
        )

    # 4. Axioms & Bound Audit
    lines.extend([f"## Bound library & audit {{ #{anchors.claim('axiom-bank-and-bound-audit')} }}", ""])
    for st in ax_m.structs:
        lines.extend(_render_struct_compact(st, anchors))
    ax_funcs = _group_functions(ax_m.functions)
    for name in ("auto_include_axioms", "collect_all_audit_bounds"):
        if name in ax_funcs:
            lines.extend(_render_grouped_fn_card(name, ax_funcs[name], anchors, heading_level=3))
    other_ax = [n for n in ax_funcs if n not in ("auto_include_axioms", "collect_all_audit_bounds")]
    if other_ax:
        lines.extend(["### Family-specific axiom loaders", ""])
        lines.extend(_render_fn_table(other_ax, ax_funcs))

    # 5. Counterexample refutation
    lines.extend([f"## Counterexample refutation {{ #{anchors.claim('counterexample-refutation')} }}", ""])
    for name, items in _group_functions(ref_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))

    # 6. Rewriting & KBO
    lines.extend([f"## Rewriting & KBO ordering {{ #{anchors.claim('rewriting-and-kbo')} }}", ""])
    for st in rew_m.structs:
        if st.name in ("RewriteRule", "UnitEntry"):
            continue
        lines.extend(_render_struct_compact(st, anchors, show_fields=False))
    for name, items in _group_functions(kbo_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))
    lines.extend(_render_consts_table(kbo_m.consts, "KBO comparison constants", anchors))

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Page 4: Proof Verification (reference/judgment-bridge.md)
# ---------------------------------------------------------------------------


def generate_judgment_bridge() -> str:
    eng_m = parse_mojo_file(SRC_MJ / "engine.mojo")
    dom_m = parse_mojo_file(SRC_MJ / "domain_check.mojo")
    rec_m = parse_mojo_file(SRC_MJ / "reconstruct.mojo")

    anchors = AnchorTracker()
    lines = [
        "<!-- Generated by scripts/gen_docs.py from src/metitarski_judgment/*.mojo. Do not edit manually. -->",
        "",
        "# Proof Verification Reference (`metitarski_judgment`)",
        "",
        "Everything on this page is exported from `metitarski_judgment` (`from metitarski_judgment import ...`). Use it to enforce finite-real domain guards, independently replay every step of a proof cone, and inspect whether any step relied on Z3.",
        "",
        "## Quick lookup { #quick-lookup }",
        "",
        "| Task | Symbols |",
        "|---|---|",
        "| **Prove & verify in one call** | [`MetiTarskiEngine`](#metitarskiengine), [`EngineOutcome`](#engineoutcome) |",
        "| **Finite-real domain checks** | [`DomainContext`](#domaincontext), [`DomainCheckResult`](#domaincheckresult), [`classify_scalar_domain`](#classify_scalar_domain) |",
        "| **Independent proof replay** | [`reconstruct_recipe`](#reconstruct_recipe), [`JudgmentRecipe`](#judgmentrecipe), [`RecipeOp`](#recipeop), [`ExternalClaimRecord`](#externalclaimrecord) |",
        "| **Status & evidence codes** | [`ENGINE_*`](#engine-and-domain-constants), [`DOMAIN_*`](#engine-and-domain-constants), [`DEP_*` / `EVIDENCE_*` / `OP_*`](#dependency-evidence-and-recipe-constants) |",
        "",
    ]

    # 1. Engine
    lines.extend([f"## `MetiTarskiEngine` facade {{ #{anchors.claim('metitarskiengine-facade')} }}", ""])
    lines.extend([
        f"### `EngineOutcome` {{ #{anchors.claim('engineoutcome')} .api-name }}",
        "",
        "Closed `Choice[EngineOutcomeKind]`: checked proof, domain refusal, counterexample, incomplete search, or verification failure. Each alternative stores only its required payloads.",
        "Use `engine_outcome_status`, `engine_outcome_is_checked`, `engine_outcome_message`, `engine_outcome_domain_check`, `engine_outcome_recipe`, and `engine_outcome_prove_result` for compatibility projections.",
        "",
    ])
    for st in eng_m.structs:
        featured = {"prove_checked"} if st.name == "MetiTarskiEngine" else None
        lines.extend(_render_struct_compact(st, anchors, snippet=SNIPPETS.get(st.name), featured_methods=featured))

    # 2. Domain Check
    lines.extend([f"## Finite-real domain checking {{ #{anchors.claim('scalar-domain-checking')} }}", ""])
    lines.extend([
        f"### `DomainCheckResult` {{ #{anchors.claim('domaincheckresult')} .api-name }}",
        "",
        "`Result[ValidatedDomain, Choice[DomainError]]`. Domain errors are closed alternatives for missing finite-real guards, an empty goal, or an out-of-domain term.",
        "Use `domain_check_status`, `domain_check_reason`, and `domain_missing_real_symbols` for computed compatibility projections.",
        "",
    ])
    for st in dom_m.structs:
        lines.extend(_render_struct_compact(st, anchors))
    for name, items in _group_functions(dom_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))

    # 3. Proof Reconstruction
    lines.extend([f"## Proof reconstruction & recipes {{ #{anchors.claim('proof-reconstruction-and-recipes')} }}", ""])
    for st in rec_m.structs:
        lines.extend(_render_struct_compact(st, anchors))
    for name, items in _group_functions(rec_m.functions).items():
        lines.extend(_render_grouped_fn_card(name, items, anchors, heading_level=3))

    # 4. Constants
    eng_notes = {
        "ENGINE_PROVED_CHECKED": "Computed status for the checked-proof alternative, which always contains a verified recipe",
        "ENGINE_REFUSED_DOMAIN": "Refused before search because one or more variables lacked a finite-real guard",
        "ENGINE_COUNTEREXAMPLE": "Refuted by pre-flight counterexample sampling",
        "ENGINE_INCOMPLETE": "Prover did not close a proof within the configured budget",
        "ENGINE_VERIFY_FAILED": "Independent proof-cone verifier rejected the proof",
        "DOMAIN_OK": "All ordered and special-function variables are certified finite real",
        "DOMAIN_MISSING_REAL_GUARD": "One or more symbols are missing from `DomainContext`",
        "DOMAIN_EMPTY_GOAL": "No goal clauses were supplied",
    }
    lines.extend(_render_consts_table(eng_m.consts + dom_m.consts, "Engine and domain constants", anchors, notes=eng_notes))

    rec_notes = {
        "DEP_CORE": "Native exact arithmetic, ICP, or 1D CAD step (no external oracle)",
        "DEP_PROFILE_AXIOM": "Audited built-in special-function bound axiom",
        "DEP_THEOREM": "Derived inference step (resolution, paramodulation, splitting)",
        "DEP_IMPORTED_STATEMENT": "Imported external statement",
        "DEP_EXTERNAL": "Multivariate nonlinear RCF step solved by `z3_mojo`",
        "EVIDENCE_CHECKED": "Every step in the proof cone passed independent verification",
        "EVIDENCE_UNCHECKED": "Proof was not independently verified",
        "OP_ASSUME": "Goal assumption leaf",
        "OP_THEOREM": "Standard theorem inference",
        "OP_AUDITED_BOUND": "Audited special-function bound leaf",
        "OP_RESOLVE": "Binary resolution / factoring / reflexivity resolution",
        "OP_PARAMOD": "Ordered paramodulation / demodulation",
        "OP_PRODUCT_SPLIT": "Product, equality, square, or quotient split",
        "OP_CASE_SPLIT": "`SplitStack` case split",
        "OP_RCF_NATIVE": "Algebraic decision verified natively (ICP / `poly_mojo` 1D CAD)",
        "OP_RCF_EXTERNAL_CLAIM": "Algebraic decision discharged by `z3_mojo` (`DEP_EXTERNAL`)",
    }
    lines.extend(_render_consts_table(rec_m.consts, "Dependency, evidence, and recipe constants", anchors, notes=rec_notes))

    return "\n".join(lines).rstrip() + "\n"


def main() -> int:
    REF_DIR.mkdir(parents=True, exist_ok=True)
    outputs = {
        REF_DIR / "mojo-api.md": generate_mojo_api(),
        REF_DIR / "prover-api.md": generate_prover_api(),
        REF_DIR / "rcf-and-axioms.md": generate_rcf_and_axioms(),
        REF_DIR / "judgment-bridge.md": generate_judgment_bridge(),
    }
    for path, content in outputs.items():
        path.write_text(content)
        print(f"Wrote {path.relative_to(ROOT)} ({len(content.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
