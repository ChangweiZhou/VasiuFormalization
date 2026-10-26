import RequestProject.Vasiu.ProperTargetCurveExtension
import RequestProject.Vasiu.ProjectiveLineGenericParameter

/-! The field action is derived from the original structure morphism at the
original generic stalk. The resulting global map retains exactly the supplied t.
No nonconstancy, finiteness or replacement coordinate is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem exists_projectiveParameter_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (t : X.functionField) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    ∃ g : X ⟶ ProjectiveLine.P1Proj K,
      g ≫ ProjectiveLine.p1Struct K = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g =
        ProjectiveLine.genericParameterMap K X.functionField t := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  apply exists_global_over_base_of_smoothCurve_to_proper K sX
    (ProjectiveLine.p1Struct K) (ProjectiveLine.genericParameterMap K X.functionField t)
  rw [ProjectiveLine.genericParameterMap_over_base]
  exact Spec.map_preimage _

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_projectiveParameter_of_smoothCurve
