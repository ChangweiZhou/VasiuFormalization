# Witt-lift branch étaleness report

`Conditional/WittLiftToCover.lean` constructs the closed reduction prime and the canonical localization map to the DVR. `WittLiftToCoverData` packages a chosen branch, completed local base, actual raw completed two-group tower, completed branch comparison, and only the standard inputs consumed by the completed theorem.

`strongLocalRingEtale_of_wittLiftToCover` invokes `sectioned_finite_twoGroup_localCover_isEtale`. `etaleAtPrime_of_wittLiftToCover` converts that result to scheme-theoretic pointwise étaleness. `all_primesOver_etale_of_wittLift` uses finite-Galois transitivity to propagate it to every prime over the same Witt reduction point.

The new structure stores none of `LocalKummerPresentation`, a generic lift/root, `HorizontalEvenMultiplicity`, `QuadraticGenericFiberData`, a first bad stage, or an étaleness conclusion. The full project builds without `sorry` or `admit` in the new module.
