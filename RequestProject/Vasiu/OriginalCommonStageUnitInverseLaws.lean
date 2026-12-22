import RequestProject.Vasiu.OriginalSixLawsFixedModelEventually
import RequestProject.Vasiu.CartesianUnitInverseWords
import RequestProject.Vasiu.CoefficientStageLawReflection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)

theorem unit_inverse_laws_at_common_stage
    (heq : ∀ r : UnitInverseWordIndex,
      finiteCoefficientBaseChangeTransition p0 h ≫ O.groupLawLeft (.inl r) ≫
          pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) =
      finiteCoefficientBaseChangeTransition p0 h ≫ O.groupLawRight (.inl r) ≫
          pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) :
    let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
    ∀ r, unitInverseWord (pullback.snd _ _)
      (cartesianOperationOne H O.one O.one_hom) (cartesianOperationInv H O.inv O.inv_hom)
      (cartesianOperationOne_snd H O.one O.one_hom) (cartesianOperationInv_snd H O.inv O.inv_hom)
      (cartesianOperationMul H O.mul O.mul_hom) r =
      unitInverseWordTarget (pullback.snd _ _) (cartesianOperationOne H O.one O.one_hom) r := by
  dsimp only
  intro r
  let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
  apply coefficient_stage_law_of_fixedModel_equality p0 p0 h
    (O.groupLawLeft (.inl r)) (O.groupLawRight (.inl r))
  · exact cartesian_unitInverseWord_naturality _ O.one O.inv O.one_hom O.inv_hom
      H O.mul O.mul_hom r
  · exact cartesian_unitInverseWordTarget_naturality _ O.one O.one_hom H r
  · rw [unitInverseWord_over _ _ _ _ _ _ (cartesianOperationMul_snd H O.mul O.mul_hom),
      unitInverseWordTarget_over _ _ (cartesianOperationOne_snd H O.one O.one_hom)]
  · exact heq r

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.unit_inverse_laws_at_common_stage
