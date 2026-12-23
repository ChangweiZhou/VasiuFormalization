import RequestProject.Vasiu.NativeThreeTorsionIntegralNormalization
import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant
import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! The literal normalized affine point (0,0) maps to the selected original
scheme section under the actual projective variable-change isomorphism.
This is a scheme-section equality, not merely a coordinate identification. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open NativeThreeTorsionTangentNormalization DeuringThreeCandidate
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]

lemma integralTangentChange_baseChange_curve_eq (W : WeierstrassCurve R)
    (x s y a b : R) (h : integralTangentChange x s y • W = sourceCurve a b) :
    (integralTangentChange x s y).map (algebraMap R K) • W.baseChange K =
      (sourceCurve a b).baseChange K := by
  erw [map_variableChange, h]
  rfl

lemma tangentNormalizedZeroEquation (a b : R) :
    ((sourceCurve a b).baseChange K).toAffine.Equation 0 0 := by
  simp [Affine.equation_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map, sourceCurve]

 theorem integralTangentNormalizedSection_readback (W : WeierstrassCurve R)
    (x s y a b : R) (h : integralTangentChange x s y • W = sourceCurve a b)
    (f : AffineCoordinateRing (W.baseChange K) →ₐ[K] K)
    (hx : algebraMap R K x = f (affineX (W.baseChange K)))
    (hy : algebraMap R K y = f (affineY (W.baseChange K))) :
    affineAlgSection ((sourceCurve a b).baseChange K)
        (affineEquationAlgHom _ (tangentNormalizedZeroEquation (K := K) a b)) ≫
      (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
        ((integralTangentChange x s y).map (algebraMap R K))
        ((sourceCurve a b).baseChange K)
        (integralTangentChange_baseChange_curve_eq W x s y a b h)).hom =
      affineAlgSection (W.baseChange K) f := by
  apply projectiveVariableChangeIsoOfCurveEq_section
  · simpa [affineEquationAlgHom_X, integralTangentChange, VariableChange.map] using! hx
  · simpa [affineEquationAlgHom_X, affineEquationAlgHom_Y,
      integralTangentChange, VariableChange.map] using hy

/-- Readback to any already identified actual marked section. -/
theorem integralTangentNormalizedSection_readback_marked (W : WeierstrassCurve R)
    (x s y a b : R) (h : integralTangentChange x s y • W = sourceCurve a b)
    (f : AffineCoordinateRing (W.baseChange K) →ₐ[K] K)
    (hx : algebraMap R K x = f (affineX (W.baseChange K)))
    (hy : algebraMap R K y = f (affineY (W.baseChange K)))
    (P : Spec (CommRingCat.of K) ⟶ projectiveScheme (W.baseChange K))
    (hf : affineAlgSection (W.baseChange K) f = P) :
    affineAlgSection ((sourceCurve a b).baseChange K)
        (affineEquationAlgHom _ (tangentNormalizedZeroEquation (K := K) a b)) ≫
      (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
        ((integralTangentChange x s y).map (algebraMap R K))
        ((sourceCurve a b).baseChange K)
        (integralTangentChange_baseChange_curve_eq W x s y a b h)).hom = P :=
  (integralTangentNormalizedSection_readback W x s y a b h f hx hy).trans hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.integralTangentNormalizedSection_readback
#print axioms VasiuICM.WeierstrassCubic.integralTangentNormalizedSection_readback_marked
