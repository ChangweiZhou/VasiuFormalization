import RequestProject.Vasiu.AbelianCurveIntegral
import RequestProject.Vasiu.AlignedFiniteStalkParameter
import RequestProject.Vasiu.ProjectiveParameterOrigin

/-! Original abelian curve, SAME supplied identity stalk parameter. Source
integrality, finite surjective map, base and generic/stalk equations, and image
of the identity at the actual rational origin are all produced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_finite_surjective_identity_parameter
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom] (s : Spec (.of K))
    (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    letI : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    letI : Algebra K A.carrier.functionField :=
      (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
    ∃ g : A.carrier ⟶ ProjectiveLine.P1Proj K,
      IsFinite g ∧ Surjective g ∧ g ≫ ProjectiveLine.p1Struct K = A.hom ∧
      A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ g =
        ProjectiveLine.genericParameterMap K A.carrier.functionField
          (algebraMap (A.carrier.presheaf.stalk (A.one s)) A.carrier.functionField t) ∧
      A.carrier.fromSpecStalk (A.one s) ≫ g =
        ProjectiveLine.genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t ∧
      g (A.one s) = ProjectiveLine.origin K := by
  letI : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI : Algebra K A.carrier.functionField :=
    (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
  obtain ⟨g, hf, hs, hb, hg, hx⟩ :=
    RationalExtension.exists_aligned_finite_surjective_stalk_parameter
      K A.hom (A.one s) t ht hnu
  exact ⟨g, hf, hs, hb, hg, hx,
    RationalExtension.image_eq_origin_of_stalk_alignment K (A.one s) t hnu g hx⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_finite_surjective_identity_parameter
