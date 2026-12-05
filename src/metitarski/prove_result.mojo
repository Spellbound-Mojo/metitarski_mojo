"""Proof-search outcome and statistics returned by the MetiTarski prover."""

from .clause import ProofId, MTProof
from .rcf import RCFStats


comptime STATUS_PROVED: UInt8 = 0
comptime STATUS_EXHAUSTED: UInt8 = 1
comptime STATUS_LIMIT: UInt8 = 2
comptime STATUS_COUNTEREXAMPLE: UInt8 = 3


struct ProveResult(Copyable, Movable):
    var status: UInt8
    var given_steps: Int
    var clauses_generated: Int
    var total_splits: Int
    var total_backtracks: Int
    var proof_root: ProofId
    var proof: MTProof
    var rcf_stats: RCFStats

    def __init__(
        out self,
        status: UInt8,
        given_steps: Int,
        clauses_generated: Int,
        total_splits: Int,
        total_backtracks: Int,
        proof_root: ProofId,
        var proof: MTProof,
        rcf_stats: RCFStats,
    ):
        self.status = status
        self.given_steps = given_steps
        self.clauses_generated = clauses_generated
        self.total_splits = total_splits
        self.total_backtracks = total_backtracks
        self.proof_root = proof_root
        self.proof = proof^
        self.rcf_stats = rcf_stats.copy()

    def __init__(out self, *, copy: Self):
        self.status = copy.status
        self.given_steps = copy.given_steps
        self.clauses_generated = copy.clauses_generated
        self.total_splits = copy.total_splits
        self.total_backtracks = copy.total_backtracks
        self.proof_root = copy.proof_root
        self.proof = copy.proof.copy()
        self.rcf_stats = copy.rcf_stats.copy()

    def is_proved(self) -> Bool:
        return self.status == STATUS_PROVED

    def is_counterexample(self) -> Bool:
        return self.status == STATUS_COUNTEREXAMPLE
