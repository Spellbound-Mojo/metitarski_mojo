# Soundness & verification

A theorem prover is only worth using if you can trust its axioms, arithmetic
simplifications, domain assumptions, and proofs. MetiTarski Mojo checks five
things continuously in `pixi run test`.

## 1. Finite-real domain & division-by-zero checks

When you connect a real-valued prover to a broader number system — such as
[`judgment`](https://github.com/Spellbound-Mojo/judgment)'s extended complex
`Scalar` ($\mathbb{C} \cup \{\infty, \infty_{\text{undef}}\}$) — two common
bugs can sneak in if you are not careful:

1. **Non-real values in ordered or transcendental goals.** Inequalities like
   $\exp(x) > 0$ or $\sin(x) \le 1$ are false when $x$ is complex. Before
   running the prover, `classify_scalar_domain` checks that every variable used
   in an inequality or special function is explicitly declared finite real (via
   `real_vars=[...]` or `DomainContext`). Missing guards return
   `ENGINE_REFUSED_DOMAIN` (`DOMAIN_MISSING_REAL_GUARD`).
2. **Division by zero and interior poles.** Division by zero is undefined, not
   `0`. The rational simplifier never cancels a potentially zero factor or
   clears a denominator without a non-zero or sign guard:
   - Unguarded `x / x = 1`, `1 / x != 0`, and `0 / x = 0` are not proved.
   - Guarded `x != 0 => 1 / x != 0` proves and verifies.
   - Goals that cross a pole — like
     `0 < x & x < 2 => -3*pi/4 < arctan(1 / (x - 1))` (pole at $x = 1$) — are
     rejected, while the pole-free interval `(11/10, 2)` proves cleanly.

## 2. Automated bound audit

Every built-in special-function upper and lower bound in
`src/metitarski/axioms.mojo` registers a `BoundRecord` with its function,
direction (lower or upper), rational expression, and valid domain interval.

`pixi run test-audit` (`tests/audit/test_axiom_audit.mojo`) evaluates all **111**
built-in bounds across **11,655** dense, endpoint, and near-boundary samples
(covering `exp`, `ln`, `sin`, `cos`, `tan`, `sqrt`, `cbrt`, `arctan`, `arcsin`,
`sinh`, `cosh`, and `tanh`). Any sign flip, coefficient typo, or hidden pole
fails the audit immediately.

## 3. Fast counterexample search

Before running saturation on a universally quantified conjecture,
`preflight_refute` samples the negated conjecture on a deterministic
multi-scale grid and Halton sequence with a strict `1e-9` safety margin:

- Uncertain points, equalities, near-poles, and out-of-domain points are
  ignored so false counterexamples cannot be reported.
- Clear counterexamples refute false conjectures in under a millisecond with
  zero Z3 calls (`STATUS_COUNTEREXAMPLE`).

## 4. Independent proof replay

The `metitarski_judgment` package does not take `STATUS_PROVED` on faith. When
`MetiTarskiEngine.prove_checked` (or `reconstruct_recipe`) gets an `MTProof`
back from the prover, it:

1. Extracts the minimal proof cone from assumptions and axioms down to `$false`.
2. Re-checks every inference step independently: binary resolution,
   paramodulation and demodulation, factoring, reflexivity resolution,
   arithmetic simplification, product/equality/square/quotient splitting, case
   splitting, and algebraic decision steps.
3. Produces a `JudgmentRecipe` that records exact dependency and evidence
   labels:
   - Steps solved by exact rational arithmetic, ICP, or `poly_mojo` 1D CAD are
     tagged `OP_RCF_NATIVE` (`DEP_CORE`, no external oracle).
   - Multivariate nonlinear steps solved by `z3_mojo` are explicitly tagged
     `OP_RCF_EXTERNAL_CLAIM` with an `ExternalClaimRecord` (`DEP_EXTERNAL`),
     never silently promoted to native proofs.

## 5. Tampered-proof tests

To make sure the independent verifier actually catches bad proofs,
`pixi run test-m3` feeds six deliberately corrupted proofs into
`reconstruct_recipe`:

| Case | Corruption injected | Expected result |
|---|---|---|
| 1 | Forged assumption clause not present in the goal | Rejected (`verified == False`, `EVIDENCE_UNCHECKED`) |
| 2 | Forged axiom (`2 <= cos(X)`) | Rejected |
| 3 | Fake `INF_DECISION` claiming UNSAT on satisfiable `0 <= x` | Rejected |
| 4 | Modified resolution conclusion inside the proof cone | Rejected |
| 5 | Non-empty clause at `proof_root` | Rejected |
| 6 | Extra fabricated literal appended to an algebraic deletion step | Rejected |

All six must be rejected.
