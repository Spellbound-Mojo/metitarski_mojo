"""Layer-2 `MetiTarskiEngine` facade bridging the standalone MetiTarski prover to `judgment`.

Enforces the complete proof-producing pipeline:
  1. `classify_scalar_domain` (Gate MT-G5: refuses unguarded non-real `Scalar` goals)
  2. `preflight_refute` (Gate MT-G4: catches false conjectures in < 1 ms)
  3. `prove_staged` (in-process M2 saturation + `SplitStack` + 4-tier RCF)
  4. `reconstruct_recipe` (Gates MT-G6 & MT-G8: independent cone verification + `EvidenceLabel`)

Imports ZERO private `_` APIs from `judgment_core`, `termbank`, or `judgment_shell`.
"""

import fp
from fp.adt import Cases, Choice, Data, Value
from fp.data import Result, Ok, Err
from metitarski.kbo import KBOFailure
from metitarski.term import TermArena
from metitarski.clause import Literal
from metitarski.axioms import AxiomDef
from metitarski.prover_config import ProverConfig
from metitarski.prove_result import (
    ProveResult,
    prove_result_status, prove_result_proof_root, prove_result_proof,
    STATUS_PROVED, STATUS_EXHAUSTED, STATUS_LIMIT, STATUS_COUNTEREXAMPLE,
)
from metitarski.prover import Prover, prove_staged
from metitarski.api import Expr, Formula, Solver, build_goal_clauses
from .domain_check import DomainContext, DomainCheckResult, classify_scalar_domain, domain_check_reason
from .reconstruct import JudgmentRecipe, reconstruct_recipe, EVIDENCE_UNCHECKED


comptime ENGINE_PROVED_CHECKED: UInt8 = 0
comptime ENGINE_REFUSED_DOMAIN: UInt8 = 1
comptime ENGINE_COUNTEREXAMPLE: UInt8 = 2
comptime ENGINE_INCOMPLETE: UInt8 = 3
comptime ENGINE_VERIFY_FAILED: UInt8 = 4


struct EngineDescriptorInfo(Copyable, Movable):
    var name: String
    var version: String
    var capabilities: List[String]

    def __init__(out self):
        self.name = "metitarski"
        self.version = "0.2.0"
        self.capabilities = ["PROVE", "DECIDE"]

    def __init__(out self, *, copy: Self):
        self.name = copy.name
        self.version = copy.version
        self.capabilities = copy.capabilities.copy()


@fieldwise_init
struct EngineCheckedProof(Copyable, Movable):
    var domain_check: DomainCheckResult
    var prove_result: ProveResult
    var recipe: JudgmentRecipe


@fieldwise_init
struct EngineDomainRefusal(Copyable, Movable):
    var domain_check: DomainCheckResult


@fieldwise_init
struct EngineCounterexample(Copyable, Movable):
    var domain_check: DomainCheckResult
    var prove_result: ProveResult


@fieldwise_init
struct EngineIncomplete(Copyable, Movable):
    var domain_check: DomainCheckResult
    var prove_result: ProveResult


@fieldwise_init
struct EngineVerificationFailure(Copyable, Movable):
    var domain_check: DomainCheckResult
    var prove_result: ProveResult
    var recipe: JudgmentRecipe


struct EngineOutcomeKind(Data):
    comptime Layer[R: Value] = Cases[
        EngineCheckedProof,
        EngineDomainRefusal,
        EngineCounterexample,
        EngineIncomplete,
        EngineVerificationFailure,
    ]


comptime EngineOutcome = Choice[EngineOutcomeKind]
comptime EngineResult = Result[EngineOutcome, KBOFailure]


def _checked_status(value: EngineCheckedProof) -> UInt8:
    return ENGINE_PROVED_CHECKED


def _refusal_status(value: EngineDomainRefusal) -> UInt8:
    return ENGINE_REFUSED_DOMAIN


def _counterexample_status(value: EngineCounterexample) -> UInt8:
    return ENGINE_COUNTEREXAMPLE


def _incomplete_status(value: EngineIncomplete) -> UInt8:
    return ENGINE_INCOMPLETE


def _verify_failed_status(value: EngineVerificationFailure) -> UInt8:
    return ENGINE_VERIFY_FAILED


def engine_outcome_status(outcome: EngineOutcome) -> UInt8:
    return fp.match(
        outcome,
        _checked_status,
        _refusal_status,
        _counterexample_status,
        _incomplete_status,
        _verify_failed_status,
    )


def engine_outcome_is_checked(outcome: EngineOutcome) -> Bool:
    return engine_outcome_status(outcome) == ENGINE_PROVED_CHECKED


def _checked_message(value: EngineCheckedProof) -> String:
    return "Independently verified refutation recipe"


def _refusal_message(value: EngineDomainRefusal) -> String:
    return domain_check_reason(value.domain_check)


def _counterexample_message(value: EngineCounterexample) -> String:
    return "Pre-flight counterexample refuted universal conjecture"


def _incomplete_message(value: EngineIncomplete) -> String:
    return "Prover did not close refutation within budget"


def _verify_failed_message(value: EngineVerificationFailure) -> String:
    return value.recipe.failure_reason


def engine_outcome_message(outcome: EngineOutcome) -> String:
    return fp.match(
        outcome,
        _checked_message,
        _refusal_message,
        _counterexample_message,
        _incomplete_message,
        _verify_failed_message,
    )


def _checked_domain(value: EngineCheckedProof) -> DomainCheckResult:
    return value.domain_check.copy()


def _refusal_domain(value: EngineDomainRefusal) -> DomainCheckResult:
    return value.domain_check.copy()


def _counterexample_domain(value: EngineCounterexample) -> DomainCheckResult:
    return value.domain_check.copy()


def _incomplete_domain(value: EngineIncomplete) -> DomainCheckResult:
    return value.domain_check.copy()


def _verify_failed_domain(value: EngineVerificationFailure) -> DomainCheckResult:
    return value.domain_check.copy()


def engine_outcome_domain_check(outcome: EngineOutcome) -> DomainCheckResult:
    return fp.match(
        outcome,
        _checked_domain,
        _refusal_domain,
        _counterexample_domain,
        _incomplete_domain,
        _verify_failed_domain,
    )


def _checked_recipe(value: EngineCheckedProof) -> Optional[JudgmentRecipe]:
    return value.recipe.copy()


def _refusal_recipe(value: EngineDomainRefusal) -> Optional[JudgmentRecipe]:
    return None


def _counterexample_recipe(value: EngineCounterexample) -> Optional[JudgmentRecipe]:
    return None


def _incomplete_recipe(value: EngineIncomplete) -> Optional[JudgmentRecipe]:
    return None


def _verify_failed_recipe(value: EngineVerificationFailure) -> Optional[JudgmentRecipe]:
    return value.recipe.copy()


def engine_outcome_recipe(outcome: EngineOutcome) -> Optional[JudgmentRecipe]:
    return fp.match(
        outcome,
        _checked_recipe,
        _refusal_recipe,
        _counterexample_recipe,
        _incomplete_recipe,
        _verify_failed_recipe,
    )


def _checked_proof(value: EngineCheckedProof) -> Optional[ProveResult]:
    return value.prove_result.copy()


def _refusal_proof(value: EngineDomainRefusal) -> Optional[ProveResult]:
    return None


def _counterexample_proof(value: EngineCounterexample) -> Optional[ProveResult]:
    return value.prove_result.copy()


def _incomplete_proof(value: EngineIncomplete) -> Optional[ProveResult]:
    return value.prove_result.copy()


def _verify_failed_proof(value: EngineVerificationFailure) -> Optional[ProveResult]:
    return value.prove_result.copy()


def engine_outcome_prove_result(outcome: EngineOutcome) -> Optional[ProveResult]:
    return fp.match(
        outcome,
        _checked_proof,
        _refusal_proof,
        _counterexample_proof,
        _incomplete_proof,
        _verify_failed_proof,
    )


struct MetiTarskiEngine(Copyable, Movable):
    """Proof-producing MetiTarski engine facade combining domain checks, staged proving, and independent proof verification."""

    var stage0_given: Int
    var stage1_given: Int
    var rcf_tlimit_ms: Int

    def __init__(
        out self,
        stage0_given: Int = 80,
        stage1_given: Int = 250,
        rcf_tlimit_ms: Int = 250,
    ):
        self.stage0_given = stage0_given
        self.stage1_given = stage1_given
        self.rcf_tlimit_ms = rcf_tlimit_ms

    def descriptor(self) -> EngineDescriptorInfo:
        return EngineDescriptorInfo()

    def prove_checked(
        self,
        mut arena: TermArena,
        negated_goal_clauses: List[List[Literal]],
        domain_ctx: DomainContext,
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> EngineResult:
        """Run full domain-guarded, independently verified MetiTarski proof pipeline."""
        if len(negated_goal_clauses) == 0:
            var dchk_empty = classify_scalar_domain(arena, negated_goal_clauses, domain_ctx)
            var outcome: EngineOutcome = EngineDomainRefusal(dchk_empty^)
            return Ok(outcome^)

        # 1. Scalar domain safety check (Gate MT-G5), covering both goal clauses and any user `extra_axioms`.
        var domain_clauses = negated_goal_clauses.copy()
        for ai in range(len(extra_axioms)):
            domain_clauses.append(extra_axioms[ai].lits.copy())
        var dchk = classify_scalar_domain(arena, domain_clauses, domain_ctx)
        if not dchk.is_ok():
            var outcome: EngineOutcome = EngineDomainRefusal(dchk^)
            return Ok(outcome^)

        # 2. Pre-flight counterexample check + staged saturation proof search.
        var proof: Result[ProveResult, KBOFailure]
        if len(extra_axioms) == 0:
            proof = prove_staged(
                arena,
                negated_goal_clauses,
                self.stage0_given,
                self.stage1_given,
                self.rcf_tlimit_ms,
            )
        else:
            var p0 = Prover(
                ProverConfig(
                    max_given=self.stage0_given,
                    max_clauses=2000,
                    rcf_rlimit=80_000,
                    rcf_tlimit_ms=self.rcf_tlimit_ms,
                    axiom_tier=0,
                    max_split_depth=100,
                    use_splitting=True,
                    use_preflight_refute=True,
                )
            )
            var r0 = p0.prove(arena, negated_goal_clauses, extra_axioms=extra_axioms)
            if r0.is_err():
                return Err(r0.get[1]().value.copy())
            if r0.get[0]().value.is_proved() or r0.get[0]().value.is_counterexample():
                proof = Ok(r0.get[0]().value.copy())
            else:
                var p1 = Prover(
                    ProverConfig(
                        max_given=self.stage1_given,
                        max_clauses=4500,
                        rcf_rlimit=150_000,
                        rcf_tlimit_ms=self.rcf_tlimit_ms * 2,
                        axiom_tier=1,
                        max_split_depth=100,
                        use_splitting=True,
                        use_preflight_refute=False,
                    )
                )
                proof = p1.prove(arena, negated_goal_clauses, extra_axioms=extra_axioms)
        if proof.is_err():
            return Err(proof.get[1]().value.copy())
        var res = proof.get[0]().value.copy()
        if prove_result_status(res) == STATUS_COUNTEREXAMPLE:
            var outcome: EngineOutcome = EngineCounterexample(dchk^, res^)
            return Ok(outcome^)
        if prove_result_status(res) != STATUS_PROVED:
            var outcome: EngineOutcome = EngineIncomplete(dchk^, res^)
            return Ok(outcome^)

        # 3. Independent cone verification & recipe reconstruction (Gates MT-G6 & MT-G8).
        var proved = prove_result_proof(res)
        var rec = reconstruct_recipe(
            arena,
            negated_goal_clauses,
            proved.value(),
            prove_result_proof_root(res),
            extra_axioms=extra_axioms,
        )
        if not rec.verified:
            var outcome: EngineOutcome = EngineVerificationFailure(dchk^, res^, rec^)
            return Ok(outcome^)

        var outcome: EngineOutcome = EngineCheckedProof(dchk^, res^, rec^)
        return Ok(outcome^)

    def prove_checked(
        self,
        claim: Formula,
        domain_ctx: DomainContext,
        assume: List[Formula] = List[Formula](),
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> EngineResult:
        """Run the domain-guarded, independently verified pipeline on a high-level `Formula`."""
        var clauses = build_goal_clauses(claim, assume)
        var ctx = claim.ctx()
        return self.prove_checked(ctx.arena(), clauses, domain_ctx, extra_axioms=extra_axioms)

    def prove_checked(
        self,
        claim: Formula,
        real_vars: List[Expr],
        assume: List[Formula] = List[Formula](),
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> EngineResult:
        """Run the domain-guarded, independently verified pipeline certifying `real_vars` as finite reals."""
        var domain_ctx = DomainContext()
        for i in range(len(real_vars)):
            claim.check_same_context(real_vars[i])
            domain_ctx.declare_real(real_vars[i])
        return self.prove_checked(claim, domain_ctx, assume, extra_axioms=extra_axioms)

    def prove_checked(
        self,
        solver: Solver,
        claim: Formula,
        real_vars: List[Expr],
    ) raises -> EngineResult:
        """Run the domain-guarded, independently verified pipeline using all active assumptions and axioms in `solver`."""
        solver.check_same_context(claim)
        return self.prove_checked(
            claim,
            real_vars=real_vars,
            assume=solver.assumptions(),
            extra_axioms=solver.axioms(),
        )
