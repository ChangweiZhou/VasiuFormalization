import RequestProject.Vasiu.NativeAffineThreeTorsionDivision
import RequestProject.Vasiu.WeierstrassThreeDivisionIntegralSpecialization

/-! Actual native three-torsion, rather than a supplied division-polynomial
root, produces integral coordinates and their cuspidal specialization.
Good reduction is neither assumed nor concluded. -/
noncomputable section
namespace VasiuICM.NativeAffineThreeTorsionIntegralSpecialization
open WeierstrassCurve Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
local instance : DecidableEq K := Classical.decEq K

 theorem aeval_psiThree_eq_zero (W : WeierstrassCurve R) {x y : K}
    (hP : (W.baseChange K).toAffine.Nonsingular x y)
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) : aeval x W.Ψ₃ = 0 := by
  have h := WeierstrassCubic.nativeAffineThreeTorsion_psiThree_eq_zero
    (W.baseChange K) hP hP3
  change (W.map (algebraMap R K)).Ψ₃.eval x = 0 at h
  rw [map_Ψ₃, Polynomial.eval_map] at h
  exact h

theorem exists_integral_point (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : IsUnit (3 : R)) {x y : K}
    (hP : (W.baseChange K).toAffine.Nonsingular x y)
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      W.Ψ₃.eval xR = 0 ∧ W.toAffine.Equation xR yR :=
  WeierstrassThreeDivisionIntegralSpecialization.exists_integral_point W h3
    (aeval_psiThree_eq_zero W hP hP3) hP.1

theorem exists_integral_point_in_maximalIdeal (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : IsUnit (3 : R))
    (hA : W.a₄ ∈ IsLocalRing.maximalIdeal R)
    (hB : W.a₆ ∈ IsLocalRing.maximalIdeal R) {x y : K}
    (hP : (W.baseChange K).toAffine.Nonsingular x y)
    (hP3 : 3 • Affine.Point.some _ _ hP = 0) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      xR ∈ IsLocalRing.maximalIdeal R ∧ yR ∈ IsLocalRing.maximalIdeal R :=
  WeierstrassThreeDivisionIntegralSpecialization.exists_integral_point_in_maximalIdeal
    W h3 hA hB (aeval_psiThree_eq_zero W hP hP3) hP.1

end VasiuICM.NativeAffineThreeTorsionIntegralSpecialization
#print axioms VasiuICM.NativeAffineThreeTorsionIntegralSpecialization.aeval_psiThree_eq_zero
#print axioms VasiuICM.NativeAffineThreeTorsionIntegralSpecialization.exists_integral_point
#print axioms VasiuICM.NativeAffineThreeTorsionIntegralSpecialization.exists_integral_point_in_maximalIdeal
