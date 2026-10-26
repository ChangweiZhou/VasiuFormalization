import RequestProject.Vasiu.FiniteSurjectiveStalkParameter
import RequestProject.Vasiu.StalkProjectiveParameterAlignment

/-! The SAME finite surjective map is aligned with the ORIGINAL stalk parameter,
not merely with a field-coordinate associate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem exists_aligned_finite_surjective_stalk_parameter
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX] [IsProper sX]
    (x : X) (t : X.presheaf.stalk x) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    ∃ g : X ⟶ ProjectiveLine.P1Proj K,
      IsFinite g ∧ Surjective g ∧ g ≫ ProjectiveLine.p1Struct K = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g =
        ProjectiveLine.genericParameterMap K X.functionField
          (algebraMap (X.presheaf.stalk x) X.functionField t) ∧
      X.fromSpecStalk x ≫ g = ProjectiveLine.genericParameterMap K (X.presheaf.stalk x) t := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  obtain ⟨g, hf, hs, hb, hg⟩ :=
    exists_finite_surjective_projectiveParameter_of_stalk_parameter K sX x t ht hnu
  exact ⟨g, hf, hs, hb, hg, stalk_projectiveParameter_alignment K sX x t g hg⟩

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_aligned_finite_surjective_stalk_parameter
