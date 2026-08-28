# Localized Tower Propagation Report

## Completed

- Constructed `localizedAdjacentAction` from the supplied action.
- Proved its fraction-constructor, algebra-map, and localized-base formulas.
- Added the exact narrow `LocalizationTameInvariantPackage` and exposed its one-algebra result as `localization_fixedSubalgebra_equiv`.
- Kept all tower-wide propagation conclusions out of package fields.

## Blocking theorem

The exact blocker is **localization commutes with tame fixed points in the equivalence form required by the tower**.

The current raw adjacent hypothesis `Algebra.IsInvariant` only asserts that invariant upper elements come from the lower ring. It does not make the lower-to-upper algebra map injective. Hence it cannot identify the lower ring, or its localization, with the fixed subalgebra. The current `RawCompletedTwoGroupStageSystem` stores neither injectivity nor a localized fixed-algebra equivalence.

A minimal repair is to add one of the following source assumptions for every adjacent stage:

1. `Function.Injective (T.semilocalStageMap i)`, together with the existing invariant hypothesis; or
2. directly, the exact one-stage localized lower/fixed-subalgebra equivalence.

A further explicit hypothesis is needed to prove that the adjacent group order is a unit after inverting the vertical uniformizer unless the project records that the vertical uniformizer is associated to `2`.

## Not asserted

No declaration asserts one-step descent, raw-stage propagation, selected-stage propagation, or the principal theorem. This avoids replacing the missing fixed-ring identification with a conclusion-bearing package.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.
