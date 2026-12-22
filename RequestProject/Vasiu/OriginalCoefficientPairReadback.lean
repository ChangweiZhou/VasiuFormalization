import RequestProject.Vasiu.OriginalCommonCoefficientOperationReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical original-to-stage pair map, not an independently chosen
comparison, identifies both multiplication sources. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)
  (j : (FiniteCoefficientIndex D R)ᵒᵖ)

abbrev originalToCoefficientStage : A.carrier ⟶ finiteCoefficientBaseChangeObj p0 j :=
  e.inv ≫ finiteCoefficientBaseChangeProjection p0 j

include he in
theorem originalToCoefficientStage_over :
    originalToCoefficientStage A p0 e j ≫ pullback.snd _ _ =
      A.hom ≫ (finiteCoefficientSpecCone D R).π.app j := by
  rw [originalToCoefficientStage,Category.assoc,finiteCoefficientBaseChangeProjection_snd,
    ← Category.assoc,he]

def originalPairToCoefficientStage : pullback A.hom A.hom ⟶
    pullback (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) :=
  pullback.map A.hom A.hom _ _ (originalToCoefficientStage A p0 e j)
    (originalToCoefficientStage A p0 e j) ((finiteCoefficientSpecCone D R).π.app j)
    (originalToCoefficientStage_over A p0 e he j).symm
    (originalToCoefficientStage_over A p0 e he j).symm

theorem originalPairToCoefficientStage_comparison :
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
        originalPairToCoefficientStage A p0 e he j =
      finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
        (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom := by
  apply pullback.hom_ext
  · simp only [originalPairToCoefficientStage,pullback.map,pullback.lift_fst,
      Category.assoc,originalProductBaseChangeComparison_hom_fst_assoc,
      originalToCoefficientStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeLeft,finiteCoefficientBaseChangeProjection,Category.assoc]
  · simp only [originalPairToCoefficientStage,pullback.map,pullback.lift_snd,
      Category.assoc,originalProductBaseChangeComparison_hom_snd_assoc,
      originalToCoefficientStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeRight,finiteCoefficientBaseChangeProjection,Category.assoc]

namespace OriginalCoefficientOperationData
variable (O : A.OriginalCoefficientOperationData p0 e he j)

theorem mul_canonicalPair_readback :
    originalPairToCoefficientStage A p0 e he j ≫ O.mul =
      A.mul ≫ originalToCoefficientStage A p0 e j := by
  apply (cancel_epi (originalProductBaseChangeComparison p0
    (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom).mp
  rw [← Category.assoc,originalPairToCoefficientStage_comparison]
  simpa only [Category.assoc,originalToCoefficientStage] using! O.mul_full_readback

end OriginalCoefficientOperationData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalPairToCoefficientStage_comparison
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.mul_canonicalPair_readback
