import RequestProject.Vasiu.OriginalCommonCoefficientOperations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Full morphism readbacks of the SAME stage operations. Each equality uses
BOTH pullback projections; the first projection is not treated as a mono. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

theorem one_full_readback :
    (finiteCoefficientSpecCone D R).π.app j ≫ O.one =
      A.one ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 j := by
  apply pullback.hom_ext
  · simpa only [Category.assoc,finiteCoefficientBaseChangeProjection_fst] using! O.one_readback
  · simp only [Category.assoc,O.one_hom,Category.comp_id,
      finiteCoefficientBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.one,A.one_hom,Category.id_comp]

theorem inv_full_readback :
    finiteCoefficientBaseChangeProjection p0 j ≫ O.inv =
      e.hom ≫ A.inv ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 j := by
  have heh : e.hom ≫ A.hom = pullback.snd _ _ := by
    rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
  apply pullback.hom_ext
  · simpa only [Category.assoc,finiteCoefficientBaseChangeProjection_fst] using! O.inv_readback
  · simp only [Category.assoc,O.inv_hom,finiteCoefficientBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.inv,A.inv_hom,
      ← Category.assoc e.hom,heh]

theorem mul_full_readback :
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
        O.mul =
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
      A.mul ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 j := by
  apply pullback.hom_ext
  · simpa only [Category.assoc,finiteCoefficientBaseChangeProjection_fst] using! O.mul_readback
  · simp only [Category.assoc,O.mul_hom,relativeProductBaseChangeIso_hom_fst_snd,
      finiteCoefficientBaseChangeProjection_snd]
    rw [← Category.assoc e.inv,he,← Category.assoc A.mul,A.mul_hom]
    simp only [Category.assoc]
    rw [originalProductBaseChangeComparison_hom_structure_assoc]

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.one_full_readback
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.inv_full_readback
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.mul_full_readback
