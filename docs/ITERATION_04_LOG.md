# Iteration 4 log

Started 2026-09-26, after iteration 3 closed with the recursive tower `Y(3ⁿ⁺²)` over `Y(9)`
(`docs/ITERATION_03_LOG.md`).

## Plan

Lane T (corrected transfer path), first:

1. **Retype `CorrectedPreabelianTransferData`.** Replace the old finite-level-EP fields
   `baseModel_isICM`, `coverModel_isICM` (`B.IsIntegralCanonicalModel`, which asserts the
   extension property at a finite level) with the corrected predicates:
   - base: `B.IsFiniteLevelOfICM` (finite-level geometry plus an all-level pro-étale cover
     with the extension property);
   - cover: `B.IsFiniteLevelModel` (geometry only). Its all-level extension property is
     derived from the base by `TransferCoverFromBase` (Va3 3.2.3.1 5)).

   Producers keep compiling through `IsIntegralCanonicalModel.toIsFiniteLevelOfICM` /
   `toIsFiniteLevelModel`. The point is that the transfer structure no longer demands the old
   predicate.
2. Remove or re-route the three single-object EP theorems derived from the old fields:
   `baseModel_extensionProperty`, `coverModel_extensionProperty`,
   `baseModelOverTargetPrime_extensionProperty`.
3. `ofGeometry` targets the corrected witness end to end.

Then:
* `descendedStabilizerAction` without component EP;
* corrected Remark 3.2.15;
* quasi-compactness in the finite-level predicate.

Later lanes: the Hecke action on the tower; the `Sh_{K(3ⁿ)}` comparison (K-CERT).

## Progress

### T1 — `CorrectedPreabelianTransferData` retyped

The old fields `baseModel_isICM` / `coverModel_isICM` (`B.IsIntegralCanonicalModel`, i.e.
extension property at the finite level) are gone.

**New fields** (the generic isomorphisms are data, not hidden in an `∃`, so producers keep
the definitional equalities their proofs rely on):

* `baseGenericIso`, `baseModel_isSmoothIntegralModel` — finite-level geometry of `M`;
* `baseModel_allLevelEP` — a pro-étale all-level object over `M` has the extension property
  ([Va3, 3.2.3], the corrected clause);
* `coverGenericIso`, `coverModel_isSmoothIntegralModel` — finite-level geometry of `M₁`
  (its all-level EP is a theorem: `TransferCoverFromBase.coverModel_isFiniteLevelOfICM`).

**Derived theorems:** `baseModel_isFiniteLevelOfICM`, `coverModel_isFiniteLevelModel`.
`ModelGeometryBoundary.IsFiniteLevelModel` / `IsFiniteLevelOfICM` moved into the core module.

**The old finite-level EP is now explicit where it is used.**

* `BaseFiniteLevelEP` / `CoverFiniteLevelEP` are named `Prop`s.
* `baseModel_extensionProperty`, `coverModel_extensionProperty`,
  `baseModelOverTargetPrime_extensionProperty` and `sourceModel_isICM` take them as hypotheses.
* `SourceExtensionData` gains the field `sourceEP`; `sourceEP_of_coverEP` is the old derivation.

**What still needs it (the measured gap).** The Va3 6.2.3 component step in
`Va3ComponentNormalization` threads `hEP : D.BaseFiniteLevelEP` through about 40 declarations:

* the integral Hecke action on the ambient model (`baseIntegralAction`);
* `ambientModel_isICM`, the compact-quotient maps to the ambient model;
* the strict-henselian component comparison (`Va3StrictHenselianCompactQuotientComponentComparison`);
* Remark 3.2.15 (`Va3Remark3215CompactLevelOpenClosed`) and the generic closed embedding;
* and hence `va3Lemma623TransferTheorem`.

`Va3Lemma623SourceData` has the new field `hEP`.  Replacing that field by the all-level
extension property is the open step of the corrected transfer path.

**Producers.** The modular productions derive the old EPs from their own (old) ICM inputs as
theorems (`transferData_baseEP`/`_coverEP`, `fixedModularTransferData_baseEP`/`_coverEP`,
`heckeModularTransferData_baseEP`/`_coverEP`), so their public signatures are unchanged, apart
from the explicit `hEP`/`hEPc` arguments of the generic modular source-data producers.

**Build.** The focused cone (every module that mentions the transfer data or its `hrestrict`
terms, plus downstream importers) builds with `ALL OK`.  The prime-to-`p` production inputs
(`ActualModularProductionInput`) keep their own old-ICM fields; only
`CorrectedPreabelianTransferData` was retyped.

### Review after T1

Two finite-level EP residuals remain, not one: `Va3Lemma623SourceData.hEP` (ambient `M`) and
`SourceExtensionData.sourceEP` (base change of the finite cover `M₁`).  Merely replacing `hEP`
by the all-level EP is too small a step: `HasAllLevelCoverWithEP` does not record the generic
identification, the prime-to-`p` action or its equivariance.  T2 therefore introduces an
all-level source structure carrying the genuine action and re-levels the component chain on it,
removing both residuals.
