# Relative adjacent bridge report

## Current verified construction

1. **Relative algebra.** `RelativeAdjacentAlgebra T i` is defined as
   `Sᵢ ⊗[Dᵢ] Dᵢ₁`; `relativeAdjacent_moduleFinite` proves its finiteness over
   `Sᵢ` by base change.
2. **Quotient action.** `relativeAdjacentAction` is the action on the second
   tensor factor, with formula `relativeAdjacentAction_tmul`.
3. **Invariant identity.** `relativeAdjacent_isInvariant` derives the fixed-ring
   identity from the raw invariant identity, the order-two cardinality, and the
   image in `Sᵢ` of invertibility of `2` in the completed bottom base.
4. **Relative section.** `relativeAdjacentSection` is constructed by the tensor
   universal property from the selected section and next raw stage section.
   The pure-tensor, left-inclusion, and right-inclusion formulas are proved.
5. **Standard inputs.** `RelativeAdjacentStandardData` contains only selected
   base henselianity, a henselian finite-algebra decomposition, factor
   functoriality, normal local factors, and faithfulness.
6. **Selected relative factor.** `RelativeSelectedFactor T i D` is the factor
   selected by `relativeAdjacentSection`; it is not definitionally identified
   with `SelectedCompletedStage (i+1)`.
7. **Map toward the relative factor.** The raw map
   `nextRawStageToRelative : Dᵢ₁ → Eᵢ` and its pure-tensor formula are proved.
   `selectedFactorMap_to_local` supplies the general one-sided factor-selection
   lemma needed to factor this map through `Sᵢ₁`.
8. **Map toward the next selected factor.** `relativeToNextSelected : Eᵢ → Sᵢ₁`
   is constructed from the selected transition and next raw factor projection.
   Its pure-tensor and section-compatibility formulas are proved.
9. **Inverse proof.** Not yet assembled. The remaining step is to apply the
   one-sided factor-selection lemma in both directions and prove the resulting
   selected-factor maps inverse by the two surjective factor projections.
10. **Transported alternative.** Not yet assembled because item 9 is pending.
11. **Verified-tower adapter.** Not yet added; this was ordered after the
    abstract bridge.
12. **Axioms.** All completed declarations in `RelativeAdjacentBridge.lean` use
    only ordinary Lean/Mathlib foundations. A separate target-transport
    definition for quadratic generic-fibre data remains unfinished and is
    explicitly marked by `sorry`.
13. **Build.** `lake build RequestProject` succeeds (8090 jobs).
14. **Source scan.** The new relative bridge and selected-factor helper are free
    of `sorry`, `admit`, custom axioms, unsafe declarations, and
    `@[implemented_by]`. One `sorry` remains in
    `QuadraticGenericFiberData.transportTargetEquiv`, so the requested final
    cleanliness condition and principal theorem are not yet achieved.

## Exact blocker

The current blocker is the requested **proof that the two selected-factor maps
are inverse**. The raw/relative object mismatch itself has been resolved at the
algebra and section level; what remains is the final two-sided factorization and
surjectivity argument.
