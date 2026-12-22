import RequestProject.Vasiu.OriginalActualTailOperationReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual-tail canonical pair comparison; no FG stage or stage group law. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
variable (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0))))
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)
  (j : (Under b)ᵒᵖ)

abbrev originalToActualTailStage : A.carrier ⟶ actualTailBaseChangeObj p0 j :=
  e.inv ≫ actualTailBaseChangeProjection p0 j

include he in
theorem originalToActualTailStage_over :
    originalToActualTailStage A p0 e j ≫ pullback.snd _ _ =
      A.hom ≫ (actualTailSpecCone O0 b).π.app j := by
  rw [originalToActualTailStage,Category.assoc,actualTailBaseChangeProjection_snd,
    ← Category.assoc,he]

def originalPairToActualTailStage : pullback A.hom A.hom ⟶
    pullback (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) :=
  pullback.map A.hom A.hom _ _ (originalToActualTailStage A p0 e j)
    (originalToActualTailStage A p0 e j) ((actualTailSpecCone O0 b).π.app j)
    (originalToActualTailStage_over A p0 e he j).symm
    (originalToActualTailStage_over A p0 e he j).symm

theorem originalPairToActualTailStage_comparison :
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he).hom ≫
        originalPairToActualTailStage A p0 e he j =
      actualTailBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
        (relativeProductBaseChangeIso p0 ((actualTailSpecStructure O0 b).app j)).hom := by
  apply pullback.hom_ext
  · simp only [originalPairToActualTailStage,pullback.map,pullback.lift_fst,
      Category.assoc,originalProductBaseChangeComparison_hom_fst_assoc,
      originalToActualTailStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeLeft,actualTailBaseChangeProjection,Category.assoc]
  · simp only [originalPairToActualTailStage,pullback.map,pullback.lift_snd,
      Category.assoc,originalProductBaseChangeComparison_hom_snd_assoc,
      originalToActualTailStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeRight,actualTailBaseChangeProjection,Category.assoc]

namespace OriginalActualTailOperationData
variable (O : A.OriginalActualTailOperationData p0 e he j)

theorem mul_canonicalPair_readback :
    originalPairToActualTailStage A p0 e he j ≫ O.mul =
      A.mul ≫ originalToActualTailStage A p0 e j := by
  apply (cancel_epi (originalProductBaseChangeComparison p0
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he).hom).mp
  rw [← Category.assoc,originalPairToActualTailStage_comparison]
  simpa only [Category.assoc,originalToActualTailStage] using! O.mul_full_readback

end OriginalActualTailOperationData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalPairToActualTailStage_comparison
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_canonicalPair_readback
