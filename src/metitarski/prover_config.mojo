"""Configuration for the iterative MetiTarski prover."""

from .waiting import DEFAULT_MAX_WEIGHT


struct ProverConfig(Copyable, Movable):
    var max_given: Int
    var max_clauses: Int
    var max_alg_clause_syms: Int
    var rcf_rlimit: Int
    var rcf_tlimit_ms: Int
    var time_limit_ms: Int
    var axiom_tier: Int
    var max_split_depth: Int
    var use_splitting: Bool
    var use_algebraic_subsumption: Bool
    var use_preflight_refute: Bool
    var optimize_proof: Bool
    var trace: Bool
    var use_sos: Bool
    var max_run_outside_sos: Int
    var rerun_high_max_alg: Bool
    var quick_alg_simp: Bool
    var use_quotient_zero_split: Bool
    var use_sturm_deduce: Bool
    var max_weight: Float64
    var faithful_nonground_arith: Bool
    var skip_piecewise_eq_split: Bool

    def __init__(
        out self,
        max_given: Int = 500,
        max_clauses: Int = 4000,
        max_alg_clause_syms: Int = 120,
        rcf_rlimit: Int = 100_000,
        rcf_tlimit_ms: Int = 250,
        time_limit_ms: Int = 0,
        axiom_tier: Int = 0,
        max_split_depth: Int = 100,
        use_splitting: Bool = True,
        use_algebraic_subsumption: Bool = True,
        use_preflight_refute: Bool = True,
        optimize_proof: Bool = True,
        trace: Bool = False,
        use_sos: Bool = False,
        max_run_outside_sos: Int = 150,
        rerun_high_max_alg: Bool = True,
        quick_alg_simp: Bool = True,
        use_quotient_zero_split: Bool = True,
        use_sturm_deduce: Bool = True,
        max_weight: Float64 = DEFAULT_MAX_WEIGHT,
        faithful_nonground_arith: Bool = False,
        skip_piecewise_eq_split: Bool = True,
    ):
        self.max_given = max_given
        self.max_clauses = max_clauses
        self.max_alg_clause_syms = max_alg_clause_syms
        self.rcf_rlimit = rcf_rlimit
        self.rcf_tlimit_ms = rcf_tlimit_ms
        self.time_limit_ms = time_limit_ms
        self.axiom_tier = axiom_tier
        self.max_split_depth = max_split_depth
        self.use_splitting = use_splitting
        self.use_algebraic_subsumption = use_algebraic_subsumption
        self.use_preflight_refute = use_preflight_refute
        self.optimize_proof = optimize_proof
        self.trace = trace
        self.use_sos = use_sos
        self.max_run_outside_sos = max_run_outside_sos
        self.rerun_high_max_alg = rerun_high_max_alg
        self.quick_alg_simp = quick_alg_simp
        self.use_quotient_zero_split = use_quotient_zero_split
        self.use_sturm_deduce = use_sturm_deduce
        self.max_weight = max_weight
        self.faithful_nonground_arith = faithful_nonground_arith
        self.skip_piecewise_eq_split = skip_piecewise_eq_split

    @staticmethod
    def faithful(
        max_given: Int = 500,
        max_clauses: Int = 4000,
        time_limit_ms: Int = 0,
        rcf_tlimit_ms: Int = 250,
    ) -> ProverConfig:
        """Preset matching Original MetiTarski 2.4 semantics (disables Mojo-only extensions
        `quick_alg_simp`, `use_quotient_zero_split`, `use_sturm_deduce`, `use_preflight_refute`,
        enables `faithful_nonground_arith`, and uses `DEFAULT_MAX_WEIGHT = 2000.0`).
        """
        return ProverConfig(
            max_given=max_given,
            max_clauses=max_clauses,
            max_alg_clause_syms=120,
            rcf_tlimit_ms=rcf_tlimit_ms,
            time_limit_ms=time_limit_ms,
            max_split_depth=100,
            use_splitting=True,
            use_algebraic_subsumption=True,
            use_preflight_refute=False,
            optimize_proof=True,
            use_sos=False,
            max_run_outside_sos=150,
            rerun_high_max_alg=True,
            quick_alg_simp=False,
            use_quotient_zero_split=False,
            use_sturm_deduce=False,
            max_weight=DEFAULT_MAX_WEIGHT,
            faithful_nonground_arith=True,
            skip_piecewise_eq_split=False,
        )
