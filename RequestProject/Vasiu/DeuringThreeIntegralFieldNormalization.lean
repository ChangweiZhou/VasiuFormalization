import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEqEquationCongruence
import RequestProject.Vasiu.IntegralTangentNormalizedSection
import RequestProject.Vasiu.DeuringThreePositiveKernelSection

/-! Opaque scalar normalization from the actual integral changed equation to
the literal field Deuring source, preserving its actual positive section. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve NativeThreeTorsionTangentNormalization DeuringThreeCandidate
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

theorem deuringSource_baseChange_eq (a b : R) :
    (sourceCurve a b).baseChange K = sourceCurve (algebraMap R K a) (algebraMap R K b) := by
  ext <;> simp [sourceCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem integralTangent_field_curve_eq (W : WeierstrassCurve R)
    (x s y a b : R) (hnorm : integralTangentChange x s y • W = sourceCurve a b) :
    (integralTangentChange x s y).map (algebraMap R K) • W.baseChange K =
      sourceCurve (algebraMap R K a) (algebraMap R K b) :=
  (integralTangentChange_baseChange_curve_eq W x s y a b hnorm).trans
    (deuringSource_baseChange_eq (K := K) a b)

theorem integralTangent_field_positiveSection (W : WeierstrassCurve R)
    (x s y a b : R) (hnorm : integralTangentChange x s y • W = sourceCurve a b)
    [(sourceCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic] :
    positiveKernelSection (algebraMap R K a) (algebraMap R K b) ≫
      (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
        ((integralTangentChange x s y).map (algebraMap R K))
        (sourceCurve (algebraMap R K a) (algebraMap R K b))
        (integralTangent_field_curve_eq W x s y a b hnorm)).hom =
    affineAlgSection ((sourceCurve a b).baseChange K)
        (affineEquationAlgHom _ (tangentNormalizedZeroEquation (K := K) a b)) ≫
      (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
        ((integralTangentChange x s y).map (algebraMap R K))
        ((sourceCurve a b).baseChange K)
        (integralTangentChange_baseChange_curve_eq W x s y a b hnorm)).hom :=
  projectiveVariableChangeIsoOfCurveEq_equation_congr (W.baseChange K)
    ((integralTangentChange x s y).map (algebraMap R K))
    (sourceCurve (algebraMap R K a) (algebraMap R K b)) ((sourceCurve a b).baseChange K)
    (integralTangent_field_curve_eq W x s y a b hnorm)
    (integralTangentChange_baseChange_curve_eq W x s y a b hnorm) 0 0
    (positiveKernel_affineEquation (algebraMap R K a) (algebraMap R K b))
    (tangentNormalizedZeroEquation (K := K) a b)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.deuringSource_baseChange_eq
#print axioms VasiuICM.WeierstrassCubic.integralTangent_field_positiveSection
