import RequestProject.Vasiu.NativeThreeTorsionIntegralTangent
import RequestProject.Vasiu.NativeMinimalIntegralShortNormalForm

/-! The actual integral u=1 normalization at a chosen native affine
three-torsion point. Minimality and discriminant are preserved. No singular
reduction choice, quotient map, or good-reduction theorem is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeThreeTorsionTangentNormalization
open WeierstrassCurve
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
local instance integralNormalizationDecidableEq : DecidableEq K := Classical.decEq K

def integralTangentChange (x s y : R) : VariableChange R := ⟨1, x, s, y⟩

lemma integralTangentChange_discriminant (W : WeierstrassCurve R) (x s y : R) :
    (integralTangentChange x s y • W).Δ = W.Δ := by
  simp [integralTangentChange, variableChange_Δ]

lemma integralTangentChange_cFour (W : WeierstrassCurve R) (x s y : R) :
    (integralTangentChange x s y • W).c₄ = W.c₄ := by
  simp [integralTangentChange, variableChange_c₄]

lemma integralTangentChange_map (W : WeierstrassCurve R) (xR sR yR : R)
    (hs : algebraMap R K sR = (W.baseChange K).toAffine.slope
      (algebraMap R K xR) (algebraMap R K xR)
      (algebraMap R K yR) (algebraMap R K yR)) :
    (integralTangentChange xR sR yR).map (algebraMap R K) =
      tangentChange (W.baseChange K) (algebraMap R K xR) (algebraMap R K yR) := by
  ext <;> simp [integralTangentChange, tangentChange, VariableChange.map, hs]

lemma integralTangentChange_coefficients (W : WeierstrassCurve R) (xR sR yR : R)
    (hP : (W.baseChange K).toAffine.Nonsingular
      (algebraMap R K xR) (algebraMap R K yR))
    (hP3 : 3 • Affine.Point.some _ _ hP = 0)
    (hs : algebraMap R K sR = (W.baseChange K).toAffine.slope
      (algebraMap R K xR) (algebraMap R K xR)
      (algebraMap R K yR) (algebraMap R K yR)) :
    (integralTangentChange xR sR yR • W).a₂ = 0 ∧
    (integralTangentChange xR sR yR • W).a₄ = 0 ∧
    (integralTangentChange xR sR yR • W).a₆ = 0 := by
  have hc := tangentChange_coefficients (W.baseChange K) hP hP3
  rw [← integralTangentChange_map W xR sR yR hs] at hc
  erw [map_variableChange] at hc
  have hinj := IsFractionRing.injective R K
  refine ⟨hinj ?_, hinj ?_, hinj ?_⟩
  · simpa only [WeierstrassCurve.map, map_zero] using! hc.1
  · simpa only [WeierstrassCurve.map, map_zero] using! hc.2.1
  · simpa only [WeierstrassCurve.map, map_zero] using! hc.2.2

lemma integralTangentChange_minimal (W : WeierstrassCurve R)
    [IsMinimal R (W.baseChange K)] (x s y : R) :
    IsMinimal R ((integralTangentChange x s y • W).baseChange K) :=
  nativeMinimal_integral_variableChange_of_discriminant_eq R W
    (integralTangentChange x s y) (integralTangentChange_discriminant W x s y)

/-- The chosen actual three-torsion point produces the integral normalization;
its translations and tangent lift are witnesses, not extra assumptions. -/
theorem exists_integral_tangent_normalization (W : WeierstrassCurve R) [W.IsShortNF]
    [IsMinimal R (W.baseChange K)] (h3 : IsUnit (3 : R)) {x y : K}
    (hP : (W.baseChange K).toAffine.Nonsingular x y)
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) :
    ∃ xR sR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      algebraMap R K sR = (W.baseChange K).toAffine.slope x x y y ∧
      (integralTangentChange xR sR yR • W).a₂ = 0 ∧
      (integralTangentChange xR sR yR • W).a₄ = 0 ∧
      (integralTangentChange xR sR yR • W).a₆ = 0 ∧
      (integralTangentChange xR sR yR • W).Δ = W.Δ ∧
      (integralTangentChange xR sR yR • W).c₄ = W.c₄ ∧
      IsMinimal R ((integralTangentChange xR sR yR • W).baseChange K) := by
  obtain ⟨xR, yR, sR, hx, hy, hs, _⟩ :=
    exists_integral_point_and_tangent W h3 hP hP3
  subst x
  subst y
  obtain ⟨h2, h4, h6⟩ := integralTangentChange_coefficients W xR sR yR hP hP3 hs
  exact ⟨xR, sR, yR, rfl, rfl, hs, h2, h4, h6,
    integralTangentChange_discriminant W xR sR yR,
    integralTangentChange_cFour W xR sR yR,
    integralTangentChange_minimal W xR sR yR⟩

end VasiuICM.NativeThreeTorsionTangentNormalization
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.integralTangentChange_coefficients
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.integralTangentChange_minimal
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.exists_integral_tangent_normalization
