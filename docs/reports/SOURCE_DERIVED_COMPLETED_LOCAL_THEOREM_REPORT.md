# Source-derived completed local theorem report (2026-07-22)

`sectioned_finite_twoGroup_completedCover_isEtale_actual` is now machine checked.

## Machine-verified deductions

The proof constructs the selected tower, derives relative transition faithfulness and every adjacent alternative from the raw system, propagates étaleness away from the uniformizer to every actual selected factor, extracts the first bad stage, obtains bottom-base quadratic generic-fibre data, derives horizontal even multiplicity from source-based localizations, assembles the actual sectioned quadratic normalization data, and contradicts badness via `sectioned_quadratic_normalization_isEtale`.

## Narrow standard external packages

The theorem remains conditional only on `RelativeAdjacentStandardData`, `StrictHenselianEtaleLocalTrivialityPackage`, `LocalizationTameInvariantPackage`, `TameFiniteEtaleInvariantPackage`, `FiniteProductLocalizationPackage`, and `FiniteProductEtaleFactorPackage`.

## Primitive raw-tower data

The corrected `RawCompletedTwoGroupStageSystem` supplies the raw stages, actual adjacent order-two actions and invariant identities, injective maps, finite decompositions, compatible sections, and normal selected factors. No tower-wide propagation conclusion is stored as data.

## Geometric scope

The theorem is actual relative to this corrected raw completed tower. Construction of that raw system from the full geometric GST tower remains outside the current formalization.

## Soundness and verification

The focused module and full project build. Kernel axiom inspection for the new principal theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. The source scan finds no `sorry`, `admit`, `unsafe`, or `implemented_by` in the new modules.
