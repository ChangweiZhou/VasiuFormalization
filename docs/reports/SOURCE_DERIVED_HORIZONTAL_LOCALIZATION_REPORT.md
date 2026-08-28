# Source-derived horizontal localization report

## 1. Prime ideal and lying-over prime

`horizontalPrimeIdeal q` is definitionally `Ideal.span {q}` and
`horizontalPrimeIdeal_isPrime` proves it prime from `Prime q`.
`horizontalLyingOverPrime q hq` selects a genuine prime of the finite faithful
integral extension above this ideal using Mathlib's lying-over theorem.  Its
primality and `LiesOver` identity are separate verified instances.

## 2. Local rings and algebra structures

The resulting rings are the actual Mathlib localizations
`Localization.AtPrime (horizontalPrimeIdeal q)` and
`Localization.AtPrime (horizontalLyingOverPrime q hq)`.  Mathlib installs their
domain/local-ring structures and the localized algebra/scalar-tower structure
from `LiesOver`.

## 3. Actual odd UFD square class

`exists_pow_mul_not_divisible_of_multiplicity` proves
`z = q ^ multiplicity q z * a` with `q ∤ a` using maximal-power factorization
and the defining multiplicity characterization.

`exists_local_odd_squareclass_actual` applies this theorem to
`Q.integralRepresentative`, converts odd multiplicity to `2*m+1`, explicitly
constructs the inverse of the localized residual factor, and proves

```text
map(z₀) = map(q)^(2*m+1) * u
```

for an actual unit `u` of the prime localization.  It has no dependency on
`ActualHeightOneQuadraticLocalizationInput` or `LocalOddSquareclassWitness`.

## 4. Fraction-field diagram

`fracAAlgEquivFracR`, `fracAEquivFracR`, and `fracBEquivFracE` construct the
canonical fraction-field equivalences.  `fracAEquivFracR_algebraMap` proves
compatibility on integral elements.  The full source/target commutative square
remains the exact unresolved fraction-field-localization compatibility goal.

## 5. Adjusted root in `FractionRing B`

Not yet assembled.  It depends on the full fraction-field commutative square in
item 4.

## 6. Normality pullback to `B`

`normal_horizontalLocalization` proves that localization at the selected target
prime preserves integral closedness, directly using Mathlib's localization
normality theorem.

## 7. Actual local étaleness

Not yet proved.  The exact unresolved goal is iterated localization/base change
from `Localization.Away π` to the horizontal local rings.

## 8. Reduced-special-fibre contradiction

The already verified theorem
`no_square_eq_prime_mul_unit_of_etale_localization` remains available and is the
intended final contradiction once the adjusted integral root and local
étaleness have been constructed.

## 9. Source-derived horizontal parity

`horizontalEven_of_etaleAwayUniformizer_sourceDerived` is not yet proved because
items 4, 5, and 7 remain.

## 10. Deprecated wrappers

The declarations based on `ActualHeightOneQuadraticLocalizationInput` and
`LocalOddSquareclassWitness` remain in their historical file for compatibility,
but the new source-derived declarations do not depend on them.

## 11. Axioms

Kernel checks for `exists_local_odd_squareclass_actual` and
`normal_horizontalLocalization` report only `propext`, `Classical.choice`, and
`Quot.sound`.

## 12. Build and source hygiene

The complete `RequestProject` target builds successfully.  The new Lean files
contain no `sorry`, `admit`, `exact?`, custom axiom, unsafe declaration, or
`implemented_by` attribute.

## Exact stopping-rule blocker

The exact blocker is **fraction-field localization compatibility**: proving the
commutative diagram between `Frac(R) → Frac(E)` and the fraction fields of the
two actual prime localizations.  No package carrying a unit, adjusted root,
integral root, local étaleness, or parity conclusion was introduced.
