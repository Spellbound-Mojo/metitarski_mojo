"""Closed proof-search outcome with common statistics and a proof only on success."""

import fp
from fp.adt import Cases, Choice, Data, Value
from .clause import ProofId, MTProof, NO_PROOF
from .rcf import RCFStats


comptime STATUS_PROVED: UInt8 = 0
comptime STATUS_EXHAUSTED: UInt8 = 1
comptime STATUS_LIMIT: UInt8 = 2
comptime STATUS_COUNTEREXAMPLE: UInt8 = 3


@fieldwise_init
struct ProofSucceeded(Copyable, Movable):
    var proof_root: ProofId
    var proof: MTProof


@fieldwise_init
struct ProofCounterexample(Copyable, Movable):
    pass


@fieldwise_init
struct ProofExhausted(Copyable, Movable):
    pass


@fieldwise_init
struct ProofLimit(Copyable, Movable):
    pass


struct ProveOutcome(Data):
    comptime Layer[R: Value] = Cases[ProofSucceeded, ProofCounterexample, ProofExhausted, ProofLimit]


struct ProveResult(Copyable, Movable):
    var outcome: Choice[ProveOutcome]
    var given_steps: Int
    var clauses_generated: Int
    var total_splits: Int
    var total_backtracks: Int
    var rcf_stats: RCFStats

    def __init__(
        out self,
        var outcome: Choice[ProveOutcome],
        given_steps: Int,
        clauses_generated: Int,
        total_splits: Int,
        total_backtracks: Int,
        rcf_stats: RCFStats,
    ):
        self.outcome = outcome^
        self.given_steps = given_steps
        self.clauses_generated = clauses_generated
        self.total_splits = total_splits
        self.total_backtracks = total_backtracks
        self.rcf_stats = rcf_stats.copy()

    def __init__(out self, *, copy: Self):
        self.outcome = copy.outcome.copy()
        self.given_steps = copy.given_steps
        self.clauses_generated = copy.clauses_generated
        self.total_splits = copy.total_splits
        self.total_backtracks = copy.total_backtracks
        self.rcf_stats = copy.rcf_stats.copy()

    def is_proved(self) -> Bool:
        return prove_result_status(self) == STATUS_PROVED

    def is_counterexample(self) -> Bool:
        return prove_result_status(self) == STATUS_COUNTEREXAMPLE


def make_prove_result(
    status: UInt8,
    given_steps: Int,
    clauses_generated: Int,
    total_splits: Int,
    total_backtracks: Int,
    proof_root: ProofId,
    var proof: MTProof,
    rcf_stats: RCFStats,
) -> ProveResult:
    if status == STATUS_PROVED:
        var outcome: Choice[ProveOutcome] = ProofSucceeded(proof_root, proof^)
        return ProveResult(outcome^, given_steps, clauses_generated, total_splits, total_backtracks, rcf_stats)
    if status == STATUS_COUNTEREXAMPLE:
        var outcome: Choice[ProveOutcome] = ProofCounterexample()
        return ProveResult(outcome^, given_steps, clauses_generated, total_splits, total_backtracks, rcf_stats)
    if status == STATUS_EXHAUSTED:
        var outcome: Choice[ProveOutcome] = ProofExhausted()
        return ProveResult(outcome^, given_steps, clauses_generated, total_splits, total_backtracks, rcf_stats)
    var outcome: Choice[ProveOutcome] = ProofLimit()
    return ProveResult(outcome^, given_steps, clauses_generated, total_splits, total_backtracks, rcf_stats)


def _succeeded_status(value: ProofSucceeded) -> UInt8:
    return STATUS_PROVED


def _counterexample_status(value: ProofCounterexample) -> UInt8:
    return STATUS_COUNTEREXAMPLE


def _exhausted_status(value: ProofExhausted) -> UInt8:
    return STATUS_EXHAUSTED


def _limit_status(value: ProofLimit) -> UInt8:
    return STATUS_LIMIT


def prove_result_status(result: ProveResult) -> UInt8:
    return fp.match(result.outcome, _succeeded_status, _counterexample_status, _exhausted_status, _limit_status)


def _succeeded_root(value: ProofSucceeded) -> ProofId:
    return value.proof_root


def _counterexample_root(value: ProofCounterexample) -> ProofId:
    return NO_PROOF


def _exhausted_root(value: ProofExhausted) -> ProofId:
    return NO_PROOF


def _limit_root(value: ProofLimit) -> ProofId:
    return NO_PROOF


def prove_result_proof_root(result: ProveResult) -> ProofId:
    return fp.match(result.outcome, _succeeded_root, _counterexample_root, _exhausted_root, _limit_root)


def _succeeded_proof(value: ProofSucceeded) -> Optional[MTProof]:
    return value.proof.copy()


def _counterexample_proof(value: ProofCounterexample) -> Optional[MTProof]:
    return None


def _exhausted_proof(value: ProofExhausted) -> Optional[MTProof]:
    return None


def _limit_proof(value: ProofLimit) -> Optional[MTProof]:
    return None


def prove_result_proof(result: ProveResult) -> Optional[MTProof]:
    return fp.match(result.outcome, _succeeded_proof, _counterexample_proof, _exhausted_proof, _limit_proof)
