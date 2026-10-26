import RequestProject.Vasiu.FiniteProjectiveParameter
import RequestProject.Vasiu.StalkParameterScalarCompatibility

/-! Actual finite map for the supplied original nonzero nonunit stalk parameter.
All scalar compatibility, transcendence, stalk extension, and fibre finiteness
are derived. The original field base and literal function-field image remain. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem exists_finite_projectiveParameter_of_stalk_parameter
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX] [IsProper sX]
    (x : X) (t : X.presheaf.stalk x) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    ∃ g : X ⟶ ProjectiveLine.P1Proj K,
      IsFinite g ∧ g ≫ ProjectiveLine.p1Struct K = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g =
        ProjectiveLine.genericParameterMap K X.functionField
          (algebraMap (X.presheaf.stalk x) X.functionField t) := by
  exact exists_finite_projectiveParameter_of_smoothCurve K sX _
    (transcendental_stalk_parameter_image K sX x t ht hnu)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_finite_projectiveParameter_of_stalk_parameter
