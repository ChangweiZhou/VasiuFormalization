import RequestProject.Vasiu.FiniteStalkProjectiveParameter
import RequestProject.Vasiu.ProjectiveLineDominance

/-! Surjectivity of the actual finite SAME-parameter map.
No density, dominance, surrogate parameter, or map premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem exists_finite_surjective_projectiveParameter_of_stalk_parameter
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX] [IsProper sX]
    (x : X) (t : X.presheaf.stalk x) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    ∃ g : X ⟶ ProjectiveLine.P1Proj K,
      IsFinite g ∧ Surjective g ∧ g ≫ ProjectiveLine.p1Struct K = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g =
        ProjectiveLine.genericParameterMap K X.functionField
          (algebraMap (X.presheaf.stalk x) X.functionField t) := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  obtain ⟨g, hfin, hbase, hg⟩ :=
    exists_finite_projectiveParameter_of_stalk_parameter K sX x t ht hnu
  letI : IsFinite g := hfin
  letI : IsDominant (X.fromSpecStalk (genericPoint X) ≫ g) := by
    rw [hg]
    exact ProjectiveLine.isDominant_genericParameterMap K X.functionField _
      (transcendental_stalk_parameter_image K sX x t ht hnu)
  letI : IsDominant g := IsDominant.of_comp (X.fromSpecStalk (genericPoint X)) g
  exact ⟨g, hfin, inferInstance, hbase, hg⟩

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_finite_surjective_projectiveParameter_of_stalk_parameter
