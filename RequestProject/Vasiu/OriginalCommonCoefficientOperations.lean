import RequestProject.Vasiu.CoefficientIdentitySourceProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE actual finite coefficient stage carries the original section,
inverse and multiplication with literal original readbacks. No stage group
laws, properness or connectedness are assumed or asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

structure OriginalCoefficientOperationData (j : (FiniteCoefficientIndex D R)ᵒᵖ) where
  one : (finiteCoefficientSpecDiagram D R).obj j ⟶ finiteCoefficientBaseChangeObj p0 j
  inv : finiteCoefficientBaseChangeObj p0 j ⟶ finiteCoefficientBaseChangeObj p0 j
  mul : pullback
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ⟶
    finiteCoefficientBaseChangeObj p0 j
  one_hom : one ≫ pullback.snd _ _ = 𝟙 _
  inv_hom : inv ≫ pullback.snd _ _ = pullback.snd _ _
  mul_hom : mul ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _
  one_readback : (finiteCoefficientSpecCone D R).π.app j ≫ one ≫ pullback.fst _ _ =
    A.one ≫ e.inv ≫ pullback.fst _ _
  inv_readback : finiteCoefficientBaseChangeProjection p0 j ≫ inv ≫ pullback.fst _ _ =
    e.hom ≫ A.inv ≫ e.inv ≫ pullback.fst _ _
  mul_readback :
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
        mul ≫ pullback.fst _ _ =
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
      A.mul ≫ e.inv ≫ pullback.fst _ _

theorem exists_original_common_coefficient_operations
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0] :
    ∃ j : (FiniteCoefficientIndex D R)ᵒᵖ,
      Nonempty (A.OriginalCoefficientOperationData p0 e he j) := by
  obtain ⟨j,aE,hread,haE⟩ := A.operations_descend_to_common_finite_coefficient_stage p0 e he
  obtain ⟨oneE,invE,mulE,h1,hi,hm,h1f,hif,hmf⟩ :=
    finite_coefficient_operations_of_fixed_maps p0 j aE haE
  refine ⟨j,⟨{
    one := oneE, inv := invE, mul := mulE
    one_hom := h1, inv_hom := hi, mul_hom := hm
    one_readback := ?_, inv_readback := ?_, mul_readback := ?_ }⟩⟩
  · rw [h1f,← Category.assoc,← coefficientIdentityAmbientSection_projection]
    rw [Category.assoc,hread .one]
    simp [originalOperationToFixedModel,coefficientIdentityAmbientSection,Category.assoc]
  · rw [hif]
    exact hread .inv
  · rw [hmf]
    exact hread .mul

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_original_common_coefficient_operations
