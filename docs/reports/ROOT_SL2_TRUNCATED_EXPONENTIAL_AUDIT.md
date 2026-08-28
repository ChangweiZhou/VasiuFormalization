# Root-`sl₂` truncated-exponential API audit

This audit concerns only the integral polynomial algebra in Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`.

## Pinned API results

`RequestProject/Scratch/TruncatedExponentialAPIAudit.lean` compiles probes for:

- `Nat.factorial`;
- `IsUnit`, `IsUnit.unit`, and `Units.inv`;
- `Finset.range`, `Finset.sum_mul`, `Finset.mul_sum`, and
  `Finset.sum_mul_sum`;
- `Module.End`, `pow_succ`, `Commute`, and `Commute.add_pow`;
- `Nat.choose` and `Nat.choose_mul_factorial_mul_factorial`;
- the additionally useful `Finset.antidiagonal` bounds and
  `LinearEquiv.ofLinear`.

The requested identifiers `Nat.factorial_lt_prime`, `Nat.coprime_factorial`,
and `LinearMap.one` are not present under those names in the pinned Mathlib.
The endomorphism ring `Module.End R M` nevertheless has its standard `One`
instance. Mathlib also has divided-power infrastructure based on invertibility
of a bounding factorial, but the present files retain the source-sized
pointwise factorial-unit assumption.

## Chosen integral hypothesis

The formalization deliberately uses the narrow explicit condition

```lean
∀ i < p, IsUnit ((i.factorial : ℕ) : R)
```

rather than assuming a field or a `ℚ`-algebra. This is exactly the denominator
information consumed by the polynomial. It also avoids committing this local
algebra lemma to one particular construction of a localization at `(p)`.
For an actual `p`-local base, this condition is to be supplied by the standard
fact that no positive integer below the prime `p` is divisible by `p`.

The coefficient is canonical relative to the `IsUnit` proof:

```lean
↑((hfac i i.isLt).unit⁻¹)
```

and both orders of factorial cancellation are proved.

## Scope and exact stopping point

The verified target is the implication

```text
X^p = 0  ⇒  t ↦ exp_<p(tX)
```

with the additive multiplication law and explicit inverse at `-t`. The only
high-degree vanishing needed in the one-direction convolution is the
consequence `p ≤ n → X^n = 0` of `X^p = 0`.

This work does **not** assert a Chevalley root decomposition, identify the
family with a root subgroup scheme, establish a torus weight decomposition,
prove generation of a semisimple group, or conclude smooth reductivity or
schematic-closure equality. Deriving `X^p=0` from the root-`sl₂` dimension bound
also remains separate representation-theoretic input.
