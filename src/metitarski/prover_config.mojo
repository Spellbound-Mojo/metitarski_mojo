"""Configuration and validated construction for the iterative MetiTarski prover."""

import fp
from fp.adt import Cases, Choice, Data, Value
from fp.data import Result, Ok, Err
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


struct ValidatedProverConfig(Copyable, Movable):
    """A configuration marker whose consumers enforce `validate_prover_config`.

    Mojo does not provide package-private constructors, so direct construction is an
    unchecked compatibility path. `Prover` and `Solver` revalidate this value before
    using it; callers should obtain it from `validate_prover_config`.
    """

    var _config: ProverConfig

    @doc_hidden
    def __init__(out self, var config: ProverConfig):
        self._config = config^

    def config(self) -> ProverConfig:
        return self._config.copy()


@fieldwise_init
struct ConfigInvalidLimit(Copyable, Movable):
    var field: String
    var value: Int
    var minimum: Int


@fieldwise_init
struct ConfigInvalidAxiomTier(Copyable, Movable):
    var value: Int


@fieldwise_init
struct ConfigInvalidMaxWeight(Copyable, Movable):
    var value: Float64


struct ConfigError(Data):
    comptime Layer[R: Value] = Cases[ConfigInvalidLimit, ConfigInvalidAxiomTier, ConfigInvalidMaxWeight]


comptime ConfigValidationResult = Result[ValidatedProverConfig, Choice[ConfigError]]


def _invalid_limit(field: String, value: Int, minimum: Int) -> ConfigValidationResult:
    var error: Choice[ConfigError] = ConfigInvalidLimit(field, value, minimum)
    return Err(error^)


def validate_prover_config(config: ProverConfig) -> ConfigValidationResult:
    """Validate limits before constructing prover or solver state."""
    if config.max_given <= 0:
        return _invalid_limit("max_given", config.max_given, 1)
    if config.max_clauses <= 0:
        return _invalid_limit("max_clauses", config.max_clauses, 1)
    if config.max_alg_clause_syms < 0:
        return _invalid_limit("max_alg_clause_syms", config.max_alg_clause_syms, 0)
    if config.rcf_rlimit < 0:
        return _invalid_limit("rcf_rlimit", config.rcf_rlimit, 0)
    if config.rcf_tlimit_ms < 0:
        return _invalid_limit("rcf_tlimit_ms", config.rcf_tlimit_ms, 0)
    if config.time_limit_ms < 0:
        return _invalid_limit("time_limit_ms", config.time_limit_ms, 0)
    if config.axiom_tier != 0 and config.axiom_tier != 1:
        var error: Choice[ConfigError] = ConfigInvalidAxiomTier(config.axiom_tier)
        return Err(error^)
    if config.max_split_depth < 0:
        return _invalid_limit("max_split_depth", config.max_split_depth, 0)
    if config.max_run_outside_sos < 0:
        return _invalid_limit("max_run_outside_sos", config.max_run_outside_sos, 0)
    if not config.max_weight >= 0.0:
        var error: Choice[ConfigError] = ConfigInvalidMaxWeight(config.max_weight)
        return Err(error^)
    return Ok(ValidatedProverConfig(config.copy()))


def _validated_config_or_raise(validated: ValidatedProverConfig) raises -> ProverConfig:
    """Revalidate at a consuming boundary because direct construction is not restricted."""
    var config = validated.config()
    var validation = validate_prover_config(config)
    if not validation.is_ok():
        raise Error(config_validation_message(validation))
    return config^


def _invalid_limit_field(error: ConfigInvalidLimit) -> String:
    return error.field


def _invalid_tier_field(error: ConfigInvalidAxiomTier) -> String:
    return "axiom_tier"


def _invalid_weight_field(error: ConfigInvalidMaxWeight) -> String:
    return "max_weight"


def config_error_field(error: Choice[ConfigError]) -> String:
    return fp.match(error, _invalid_limit_field, _invalid_tier_field, _invalid_weight_field)


def _invalid_limit_message(error: ConfigInvalidLimit) -> String:
    return String(t"Invalid ProverConfig.{error.field}: {error.value}; expected >= {error.minimum}")


def _invalid_tier_message(error: ConfigInvalidAxiomTier) -> String:
    return String(t"Invalid ProverConfig.axiom_tier: {error.value}; expected 0 or 1")


def _invalid_weight_message(error: ConfigInvalidMaxWeight) -> String:
    return String(t"Invalid ProverConfig.max_weight: {error.value}; expected a nonnegative number")


def config_error_message(error: Choice[ConfigError]) -> String:
    return fp.match(error, _invalid_limit_message, _invalid_tier_message, _invalid_weight_message)


def _valid_config_message(value: ValidatedProverConfig) -> String:
    return "ProverConfig is valid"


def config_validation_message(result: ConfigValidationResult) -> String:
    return result.fold(_valid_config_message, config_error_message)
