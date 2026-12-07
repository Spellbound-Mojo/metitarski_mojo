"""MetiTarski in Mojo: automatic theorem prover for real-valued special functions."""

from .term import (
    TermArena, TermId, SymId, VarId, Subst, NO_TERM,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    is_special_sym,
)
from .clause import (
    Literal, Clause, ClauseId, ProofId, NO_PROOF, ProofStep, MTProof,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION, INF_SPLIT, INF_CASE_SPLIT,
    INF_SUBST, INF_RESOLVE, INF_REFL, INF_EQUALITY,
    sort_and_dedup_lits, clause_subsumes,
)
from .kbo import (
    kbo_compare, kbo_compare_checked, select_maximal_literals, select_maximal_literals_checked,
    kbo_error_message, KBOError, KBOExactEvaluationError, KBORationalEvaluationError,
    KBOFailure, KBOComparisonResult, KBOSelectionResult,
    KBO_LESS, KBO_EQUAL, KBO_GREATER, KBO_INCOMPARABLE,
)
from .arith import (
    SPoly, RFrac, lower_rfrac, spoly_to_term,
    simplify_literal_arith, simplify_literal_arith_checked,
    simplify_clause_arith, simplify_clause_arith_checked, is_arith_tautology,
    product_split_clause, product_split_clause_checked,
    equals_split_clause, equals_split_clause_checked,
    square_split_clause, square_split_clause_checked,
    quotient_zero_split_clause_checked,
)
from .rcf import RCFEngine, RCFStats, RCF_SAT, RCF_UNSAT, RCF_UNKNOWN
from .waiting import WaitingQueue, clause_priority_weight
from .net import LiteralNet
from .rewrite import RewriteSet, UnitStore
from .split_stack import SplitStack, SplitFrame, BacktrackResult, labels_subset
from .refute import preflight_refute
from .axioms import AxiomDef, BoundRecord, auto_include_axioms, collect_all_audit_bounds
from .prover_config import (
    ProverConfig, ValidatedProverConfig, ConfigValidationResult,
    ConfigError, ConfigInvalidLimit, ConfigInvalidAxiomTier, ConfigInvalidMaxWeight,
    validate_prover_config, config_error_field, config_error_message, config_validation_message,
)
from .prove_result import (
    ProveResult, ProveOutcome, ProofSucceeded, ProofCounterexample, ProofExhausted, ProofLimit,
    prove_result_status, prove_result_proof_root, prove_result_proof,
    STATUS_PROVED, STATUS_EXHAUSTED, STATUS_LIMIT, STATUS_COUNTEREXAMPLE,
)
from .prover import Prover, prove_staged
from .tptp import (
    ParsedProblem, parse_tptp_conjecture, parse_tptp_conjecture_checked, parse_tptp_file,
    TPTPConjecture, TPTPParseResult, TPTPSourceLocation, TPTPError,
    TPTPUnexpectedCharacter, TPTPUnterminatedComment, TPTPUnterminatedString, TPTPParserFailure,
    tptp_error_message, tptp_error_location,
)
from .api import (
    Context, Func, Expr, Formula, Solver,
    Real, Reals, ExistsReal, AxiomVar, AxiomVars, Function, Axiom, LowerBoundAxiom, UpperBoundAxiom,
    RealVal, RatVal, pi,
    Not, And, Or, Implies, Iff, Eq, Ne, Le, Lt, Ge, Gt,
    exp, ln, log, sin, cos, tan,
    arcsin, arccos, arctan,
    sinh, cosh, tanh,
    sqrt, cbrt, nthrt, Abs, Min, Max,
    build_goal_clauses, check_sat, refute, format_proof, prove,
)
