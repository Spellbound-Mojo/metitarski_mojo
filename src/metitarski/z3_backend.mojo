"""Owned, lazily initialized Z3 context and MetiTarski tactic pipelines."""

from std.os import abort
from z3_mojo import Context as Z3Context, Tactic as Z3Tactic, Params as Z3Params


def _build_nlsat_tactic(
    ctx: Z3Context,
    factor: Bool,
    quick: Bool = False,
    with_min_mag: Bool = True,
) raises -> Z3Tactic:
    """Build MetiTarski 2.4's `nlsat` preprocessing + solving tactic pipeline (`SMT.sml:543-606`)."""
    var p = Z3Params(ctx)
    if quick:
        p.set_uint("max_conflicts", 3)
    p.set_bool("factor", factor)
    if with_min_mag:
        p.set_uint("min_mag", 256)
    p.set_uint("seed", 0)
    var t = Z3Tactic("simplify", ctx)
    t = t.and_then(Z3Tactic("purify-arith", ctx))
    t = t.and_then(Z3Tactic("propagate-values", ctx))
    t = t.and_then(Z3Tactic("elim-term-ite", ctx))
    t = t.and_then(Z3Tactic("solve-eqs", ctx))
    t = t.and_then(Z3Tactic("simplify", ctx))
    t = t.and_then(Z3Tactic("tseitin-cnf", ctx))
    var nl = Z3Tactic("nlsat", ctx).with_params(p)
    t = t.and_then(nl)
    return t^


struct Z3Backend(Movable):
    """Move-only owner of one lazy Z3 context and four cached tactic pipelines.

    Returned contexts share the reference-counted context owner. Returned tactics are
    reference-counted handles to the cached pipelines, not rebuilt pipelines. A backend
    is mutable and intended for one prover at a time, not concurrent solver calls.
    """
    var _ctx: Optional[Z3Context]
    var _tac_univ: Optional[Z3Tactic]
    var _tac_multiv: Optional[Z3Tactic]
    var _tac_univ_quick: Optional[Z3Tactic]
    var _tac_multiv_quick: Optional[Z3Tactic]

    def __init__(out self):
        self._ctx = None
        self._tac_univ = None
        self._tac_multiv = None
        self._tac_univ_quick = None
        self._tac_multiv_quick = None

    def context(mut self) raises -> Z3Context:
        """Lazily initialize and reuse a single Z3 context for this backend."""
        if not self._ctx:
            self._ctx = Z3Context()
        match self._ctx:
            case .Some(ctx):
                return ctx.copy()
            case .None:
                abort("Z3 context initialization did not produce a handle")

    def tactic(mut self, is_univariate: Bool, quick: Bool = False) raises -> Z3Tactic:
        """Build and cache Original MetiTarski 2.4's Z3 tactic pipelines (`SMT.sml:543-606, 660`),
        with `tseitin-cnf` placed immediately before `nlsat` so Z3 5.3.3's `factor`/`simplify`
        rewrites never feed non-CNF goals into `nlsat`:

        - Full univariate (`len(xvars) == 1`): `nlsat_no_factor_str`
        - Full multivariate (`len(xvars) >= 2`): `nlsat_factor_before_str`
        - Quick speculative (`quick=True`): `nlsat_quick_check_{univ,multiv}_str` (`:max-conflicts 3`)
        """
        var ctx = self.context()
        if quick:
            if is_univariate:
                if not self._tac_univ_quick:
                    self._tac_univ_quick = _build_nlsat_tactic(ctx, factor=False, quick=True, with_min_mag=True)
                return self._tac_univ_quick.value().copy()
            if not self._tac_multiv_quick:
                self._tac_multiv_quick = _build_nlsat_tactic(ctx, factor=True, quick=True, with_min_mag=True)
            return self._tac_multiv_quick.value().copy()
        if is_univariate:
            if not self._tac_univ:
                self._tac_univ = _build_nlsat_tactic(ctx, factor=False, quick=False, with_min_mag=True)
            return self._tac_univ.value().copy()
        if not self._tac_multiv:
            self._tac_multiv = _build_nlsat_tactic(ctx, factor=True, quick=False, with_min_mag=False)
        return self._tac_multiv.value().copy()
