import RequestProject.Conditional.SGA3CommonAmbientBigCell
import RequestProject.Conditional.AE3NormalizedRootRecovery
import RequestProject.Conditional.SGA3RepresentedBigCell

/-!
# Conditional reduced-overlap recovery through the actual SGA 3 big cell

This file assembles corrected AE.3's fourth step.  The source-facing hypotheses
are equality of the actual torus factor and ordered positive/negative products
(the latter instantiated from normalized root subgroup equality), together
with schematic density of each separately defined image open.
-/

namespace VasiuICM

/-- **Reduced-overlap represented group equality in corrected AE.3.**  The
explicit chain is common torus/root factors, equal actual big-cell maps, equal
actual image opens, and schematic density in both represented groups. -/
theorem ae3_reducedOverlap_groups_equal
    (D : CommonAmbientBigCellData)
    (commonTorus : D.torusFactor₁ = D.torusFactor₂)
    (commonNegativeRoots : D.negativeFactor₁ = D.negativeFactor₂)
    (commonPositiveRoots : D.positiveFactor₁ = D.positiveFactor₂)
    (dense₁ : D.SchematicallyDense D.image₁ (Set.range D.embedding₁))
    (dense₂ : D.SchematicallyDense D.image₂ (Set.range D.embedding₂)) :
    Set.range D.embedding₁ = Set.range D.embedding₂ := by
  have maps := D.bigCellMap_eq commonTorus commonNegativeRoots
    commonPositiveRoots
  have images := D.bigCellImage_eq maps
  exact D.representedGroups_eq_of_bigCell images dense₁ dense₂

/-- **Carrier-strengthened reduced-overlap recovery.**  This is the represented
version of the theorem above: the two candidates are actual closed subgroup
schemes of `GL_n`, the root-product domains are actual finite powers of
`𝔾ₐ`, their ordered root-product maps are constructed from the common
Chevalley root morphisms, and the conclusion is equality of the subgroup
objects themselves. -/
theorem ae3_representedReducedOverlap_groups_equal
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (commonTorus : B.torusFactor₁ = B.torusFactor₂) :
    B.subgroup₁ = B.subgroup₂ :=
  B.closedSubgroups_eq commonTorus

/-- Hopf-ideal form of the represented reduced-overlap theorem. -/
theorem ae3_representedReducedOverlap_hopfIdeals_equal
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (commonTorus : B.torusFactor₁ = B.torusFactor₂) :
    B.subgroup₁.ideal = B.subgroup₂.ideal :=
  B.hopfIdeals_eq commonTorus

end VasiuICM

#print axioms VasiuICM.ae3_reducedOverlap_groups_equal
