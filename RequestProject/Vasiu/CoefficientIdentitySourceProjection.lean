import RequestProject.Vasiu.FiniteCoefficientOperationPackaging

/-! The actual identity-source section commutes with coefficient projection.
This is a scheme-map equality proved on both literal pullback projections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open AbelianSchemeCore
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))

def coefficientIdentityAmbientSection : Spec (.of R) ⟶
    pullback (originalOperationStructure p0 .one)
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap D R))) (𝟙 _) (by
    simp [originalOperationStructure])

theorem coefficientIdentityAmbientSection_projection
    (j : (FiniteCoefficientIndex D R)ᵒᵖ) :
    coefficientIdentityAmbientSection p0 ≫
      finiteCoefficientBaseChangeProjection (originalOperationStructure p0 .one) j =
    (finiteCoefficientSpecCone D R).π.app j ≫ coefficientIdentitySourceSection p0 j := by
  apply pullback.hom_ext
  · simp only [Category.assoc,finiteCoefficientBaseChangeProjection_fst]
    change coefficientIdentityAmbientSection p0 ≫ pullback.fst _ _ =
      (finiteCoefficientSpecCone D R).π.app j ≫
        (coefficientIdentitySourceSection p0 j ≫ pullback.fst _ _)
    rw [show coefficientIdentityAmbientSection p0 ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap D R)) from pullback.lift_fst ..]
    rw [show coefficientIdentitySourceSection p0 j ≫ pullback.fst _ _ =
        (finiteCoefficientSpecStructure D R).app j from pullback.lift_fst ..]
    exact (finiteCoefficientSpecCone_structure_app j).symm
  · simp [coefficientIdentityAmbientSection,coefficientIdentitySourceSection,
      Category.assoc]

end VasiuICM
#print axioms VasiuICM.coefficientIdentityAmbientSection_projection
