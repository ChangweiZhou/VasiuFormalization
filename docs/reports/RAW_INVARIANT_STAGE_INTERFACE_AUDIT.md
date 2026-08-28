# Raw invariant-stage interface audit

## Why the old interface was insufficient

`Algebra.IsInvariant A B G` says that every fixed element of `B` lies in the image of `algebraMap A B`. It does not say that this algebra map is injective. Consequently, the former `adjacentInvariant` field did not identify the preceding raw stage with the fixed subalgebra.

## Minimal correction

`RawCompletedTwoGroupStageSystem.adjacentMapInjective` now records injectivity of each actual adjacent `AlgHom`. This is the minimal primitive datum needed to turn the image statement supplied by `Algebra.IsInvariant` into an equivalence with the fixed subalgebra. It contains no localized propagation or étaleness conclusion.

## Constructors affected

A project-wide search found no concrete or positional constructor of `RawCompletedTwoGroupStageSystem`. One proof destructured the structure positionally in `Conditional/RelativeSelectedEquivalence.lean`; it was repaired to use the named projection `adjacentFintype` and is therefore stable under the added field.

## Geometric source status

No actual geometric constructor of `RawCompletedTwoGroupStageSystem` exists in the current project. The new field remains a source/construction obligation for any future constructor arising from geometric normalization. It is not itself a construction of that tower.
