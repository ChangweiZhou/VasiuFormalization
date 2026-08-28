# Actual Completed Local Theorem — Final Dependency Audit

## Verified preferred chain so far

1. Raw completed two-group stages and actual stage decomposition.
2. Canonical localization through algebra equivalences.
3. Exact finite-product localization standard input.
4. Genuine coordinate-factor étaleness through `Algebra.Etale.factor_of_pi_equiv`.
5. Actual selected-index factor theorem `etaleAway_selectedFactor_of_decomposition`.
6. Actual localized adjacent action and its formulas.
7. Source-derived horizontal parity, first-bad-stage extraction, bottom-base quadratic transport, and sectioned quadratic normalization remain verified from the trusted baseline.

## Unclosed edge

The edge

```text
actual localized tame invariant descent
→ raw-stage étale-away propagation
```

is blocked because the raw adjacent structure map is not assumed injective. Mathlib's `Algebra.IsInvariant` field alone gives only surjectivity onto invariant elements and is insufficient for an equivalence with the fixed subalgebra. The current structure also lacks a direct proof that the adjacent group order becomes a unit in `Localization.Away π`.

## Principal theorem status

`sectioned_finite_twoGroup_completedCover_isEtale_actual` was not declared, because with the current hypotheses it would require an unproved localized fixed-ring equivalence and reverse propagation. No application-specific or conclusion-bearing package was introduced to conceal this gap.

The existing historical completed theorem continues to depend on the prohibited propagation package and is not presented as the preferred theorem.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.
