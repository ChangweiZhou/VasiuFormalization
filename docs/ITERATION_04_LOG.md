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

(filled in as the cycle runs)
