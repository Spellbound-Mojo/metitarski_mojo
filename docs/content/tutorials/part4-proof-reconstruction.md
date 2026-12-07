# Part 4: Proof reconstruction

When connecting MetiTarski Mojo to a proof-checked kernel like
[`judgment`](https://github.com/Spellbound-Mojo/judgment), a plain
`STATUS_PROVED` is not enough. You want to check that every variable is
declared finite real, replay every inference step independently, and mark any
step that used Z3 (`OP_RCF_EXTERNAL_CLAIM` / `DEP_EXTERNAL`).

Runnable source: `docs/examples/tutorial_04_proof_reconstruction.mojo`.

## 1. Enforcing finite-real domain guards

`MetiTarskiEngine.prove_checked` requires explicit certification of which
variables are finite reals, either by passing `real_vars=[x, ...]` directly or
by populating a `DomainContext`. If a goal uses `<=` or any special function on
an uncertified symbol, the engine refuses before running saturation:

```mojo
from std.testing import assert_equal
from metitarski import Context, Expr, Real, exp
from metitarski_judgment import MetiTarskiEngine, ENGINE_REFUSED_DOMAIN

var ctx = Context()
var x = Real("x", ctx)
var engine = MetiTarskiEngine()

var empty_vars = List[Expr]()
var refused = engine.prove_checked(exp(x) > 0, real_vars=empty_vars).get[0]().value.copy()
assert_equal(refused.status, ENGINE_REFUSED_DOMAIN)
```

*(When proving raw TPTP goals on a `TermArena`, build a `DomainContext()` and
call `declare_real` / `declare_real_sym` for each certified Skolem symbol.)*

## 2. Independent verification & `DEP_EXTERNAL` tracking

Once all variables are certified finite real, `prove_checked` runs
`prove_staged` and passes the resulting `MTProof` DAG through
`reconstruct_recipe`. Compare a univariate proof closed purely by native exact
arithmetic / ICP / `poly_mojo` 1D CAD against a 2-variable nonlinear proof that
invokes `z3_mojo`:

```mojo
from std.testing import assert_true, assert_false, assert_equal
from metitarski import Context, Real, RatVal, cos, ln
from metitarski_judgment import (
    MetiTarskiEngine, ENGINE_PROVED_CHECKED, DEP_EXTERNAL, EVIDENCE_CHECKED,
)

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)
var engine = MetiTarskiEngine()

# Univariate: 0 external claims (purely native arithmetic + ICP + 1D CAD)
var out2 = engine.prove_checked(cos(x) - 1 + x**2 / 2 >= 0, real_vars=[x]).get[0]().value.copy()
assert_equal(out2.status, ENGINE_PROVED_CHECKED)
var rec2 = out2.recipe.value().copy()
assert_true(rec2.verified)
assert_equal(rec2.evidence_level, EVIDENCE_CHECKED)
assert_false(rec2.has_external_claims())

# Multivariate: z3_mojo QF_NRA steps are explicitly recorded in external_claims
var out3 = engine.prove_checked(
    RatVal(1, 2, ctx) * ln(x / y) > (x - y) / (x + y),
    real_vars=[x, y],
    assume=[y > 0, y < x],
).get[0]().value.copy()
assert_true(out3.is_checked())
var rec3 = out3.recipe.value().copy()
assert_true(rec3.has_external_claims())
assert_true(rec3.has_dependency_class(DEP_EXTERNAL))
```

## 3. Division-by-zero & pole soundness

Because division by zero is not totalized to `0`, unguarded division statements
are not proved, while properly guarded versions prove and verify cleanly:

```mojo
from metitarski import Ne

assert_false(engine.prove_checked(Ne(1 / x, 0), real_vars=[x]).get[0]().value.copy().is_checked())
assert_true(engine.prove_checked(Ne(1 / x, 0), real_vars=[x], assume=[Ne(x, 0)]).get[0]().value.copy().is_checked())
```

For full details on all `EngineOutcome` statuses, `RecipeOp` tags, and
`ExternalClaimRecord` fields, see the
[Judgment bridge & verification API reference](../reference/judgment-bridge.md).
