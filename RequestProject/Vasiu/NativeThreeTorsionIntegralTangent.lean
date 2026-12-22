import RequestProject.Vasiu.NativeThreeTorsionTangentNormalization
import RequestProject.Vasiu.NativeAffineThreeTorsionIntegralSpecialization
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Actual tangent integrality, derived from the monic quadratic forced by
native order three. No tangent-integrality premise or reduction conclusion. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeThreeTorsionTangentNormalization
open WeierstrassCurve Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
local instance integralTangentDecidableEq : DecidableEq K := Classical.decEq K

 theorem exists_integral_tangent (W : WeierstrassCurve R) (xR yR : R)
    (hP : (W.baseChange K).toAffine.Nonsingular
      (algebraMap R K xR) (algebraMap R K yR))
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) :
    ∃ sR : R, algebraMap R K sR = (W.baseChange K).toAffine.slope
      (algebraMap R K xR) (algebraMap R K xR)
      (algebraMap R K yR) (algebraMap R K yR) := by
  let s := (W.baseChange K).toAffine.slope
    (algebraMap R K xR) (algebraMap R K xR)
    (algebraMap R K yR) (algebraMap R K yR)
  have hm := tangent_monic_relation (W.baseChange K) hP hP3
  have hmap3 : algebraMap R K (3 : R) = (3 : K) := map_natCast (algebraMap R K) 3
  have hi : IsIntegral R s := by
    refine ⟨X ^ 2 + C W.a₁ * X + C (-(W.a₂ + 3 * xR)),
      (isMonicOfDegree_add_add_two W.a₁ (-(W.a₂ + 3 * xR))).monic, ?_⟩
    simpa [s, sub_eq_add_neg, WeierstrassCurve.baseChange, WeierstrassCurve.map, hmap3]
      using hm
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hi

/-- Integral coordinates and the integral tangent are produced from the native
three-torsion point; no supplied integral root or tangent is used. -/
theorem exists_integral_point_and_tangent (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : IsUnit (3 : R)) {x y : K}
    (hP : (W.baseChange K).toAffine.Nonsingular x y)
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) :
    ∃ xR yR sR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      algebraMap R K sR = (W.baseChange K).toAffine.slope x x y y ∧
      W.toAffine.Equation xR yR := by
  obtain ⟨xR, yR, hx, hy, _, he⟩ :=
    NativeAffineThreeTorsionIntegralSpecialization.exists_integral_point W h3 hP hP3
  subst x
  subst y
  obtain ⟨sR, hs⟩ := exists_integral_tangent W xR yR hP hP3
  exact ⟨xR, yR, sR, rfl, rfl, hs, he⟩

end VasiuICM.NativeThreeTorsionTangentNormalization
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.exists_integral_tangent
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.exists_integral_point_and_tangent
