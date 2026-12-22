import RequestProject.Vasiu.SmoothCurveProjectiveParameter
import RequestProject.Vasiu.ProperCurveFiniteMap
import RequestProject.Vasiu.ProjectiveLineTranscendentalPoint

/-! Actual finite projective-line map retaining the supplied transcendental
parameter and original field action. No finite-fibre or map premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem exists_finite_projectiveParameter_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX] [IsProper sX]
    (t : X.functionField) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    Transcendental K t →
    ∃ g : X ⟶ ProjectiveLine.P1Proj K,
      IsFinite g ∧ g ≫ ProjectiveLine.p1Struct K = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g =
        ProjectiveLine.genericParameterMap K X.functionField t := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  intro ht
  obtain ⟨g, hbase, hg⟩ := exists_projectiveParameter_of_smoothCurve K sX t
  refine ⟨g, ?_, hbase, hg⟩
  apply isFinite_of_proper_smoothCurve_over_base K sX (ProjectiveLine.p1Struct K) g hbase
  have he : g (genericPoint X) =
      ProjectiveLine.genericParameterMap K X.functionField t (IsLocalRing.closedPoint X.functionField) := by
    have h := congrArg (fun f : Spec X.functionField ⟶ ProjectiveLine.P1Proj K =>
      f (IsLocalRing.closedPoint X.functionField)) hg
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] using! h
  rw [he]
  exact ProjectiveLine.not_isClosed_genericParameterMap_point K X.functionField t ht _

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_finite_projectiveParameter_of_smoothCurve
