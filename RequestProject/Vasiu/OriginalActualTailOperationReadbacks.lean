import RequestProject.Vasiu.OriginalActualTailOperations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Full morphism readbacks of the SAME stage operations. Each equality uses
BOTH pullback projections; the first projection is not treated as a mono. -/
/- Actual original-tail construction: original actual-tail operations, no group laws assumed. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
local instance originalActualTailOperationReadbacksFullAlgebra :
    Algebra (actualStageRing O0 b) (originalPrescribedDrinfeldLimitRing O0) :=
  actualStageFullAlgebra O0 b
variable
  {A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0)))}
  {X0 : Scheme} {p0 : X0 ⟶ Spec (.of (actualStageRing O0 b))}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (Under b)ᵒᵖ}
  (O : A.OriginalActualTailOperationData p0 e he j)

theorem one_full_readback :
    (actualTailSpecCone O0 b).π.app j ≫ O.one =
      A.one ≫ e.inv ≫ actualTailBaseChangeProjection p0 j := by
  apply pullback.hom_ext
  · simpa only [Category.assoc,actualTailBaseChangeProjection_fst] using! O.one_readback
  · simp only [Category.assoc,O.one_hom,Category.comp_id,
      actualTailBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.one,A.one_hom,Category.id_comp]

theorem inv_full_readback :
    actualTailBaseChangeProjection p0 j ≫ O.inv =
      e.hom ≫ A.inv ≫ e.inv ≫ actualTailBaseChangeProjection p0 j := by
  have heh : e.hom ≫ A.hom = pullback.snd _ _ := by
    rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
  apply pullback.hom_ext
  · simpa only [Category.assoc,actualTailBaseChangeProjection_fst] using! O.inv_readback
  · simp only [Category.assoc,O.inv_hom,actualTailBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.inv,A.inv_hom,
      ← Category.assoc e.hom,heh]

theorem mul_full_readback :
    actualTailBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((actualTailSpecStructure O0 b).app j)).hom ≫
        O.mul =
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he).hom ≫
      A.mul ≫ e.inv ≫ actualTailBaseChangeProjection p0 j := by
  apply pullback.hom_ext
  · simpa only [Category.assoc,actualTailBaseChangeProjection_fst] using! O.mul_readback
  · simp only [Category.assoc,O.mul_hom,relativeProductBaseChangeIso_hom_fst_snd,
      actualTailBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.mul,A.mul_hom]
    simp only [Category.assoc]
    rw [originalProductBaseChangeComparison_hom_structure_assoc]

end VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.one_full_readback
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.inv_full_readback
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_full_readback
