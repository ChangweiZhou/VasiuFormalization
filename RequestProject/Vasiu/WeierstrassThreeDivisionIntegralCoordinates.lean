import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Actual three-division roots and their short-Weierstrass y coordinates
are integral over a DVR where 3 is a unit. No extension of a marking, no
collision exclusion, and no semistability/good-reduction assertion is made.
The x proof uses the native leading coefficient 3 and rational root theorem.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassThreeDivisionIntegralCoordinates
open WeierstrassCurve Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every fraction-field root of the actual three-division polynomial lies in R.
No short form is needed for this x-coordinate statement. -/
theorem exists_integral_x (W : WeierstrassCurve R) (h3 : IsUnit (3 : R))
    {x : K} (hx : aeval x W.Ψ₃ = 0) : ∃ xR : R, algebraMap R K xR = x := by
  have hd := den_dvd_of_is_root hx
  rw [W.leadingCoeff_Ψ₃ h3.ne_zero] at hd
  have hu := isUnit_of_dvd_unit hd h3
  exact IsFractionRing.isInteger_of_isUnit_den hu

/-- The actual short equation supplies the y integrality missing from merely
splitting the three-division polynomial. -/
theorem exists_integral_coordinates (W : WeierstrassCurve R) (h3 : IsUnit (3 : R))
    {x y : K} (hx : aeval x W.Ψ₃ = 0)
    (hy : y ^ 2 = x ^ 3 + algebraMap R K W.a₄ * x + algebraMap R K W.a₆) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y := by
  obtain ⟨xR, hxR⟩ := exists_integral_x W h3 hx
  have hi : IsIntegral R (y ^ 2) := by
    rw [hy, ← hxR]
    exact ((isIntegral_algebraMap.pow 3).add
      (isIntegral_algebraMap.mul isIntegral_algebraMap)).add isIntegral_algebraMap
  obtain ⟨yR, hyR⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hi
  exact ⟨xR, yR, hxR, hyR⟩

/-- Native affine-equation receiver; no scalar coordinate equation is assumed
in addition to the point being on the original base-changed curve. -/
theorem exists_integral_coordinates_of_equation (W : WeierstrassCurve R)
    [W.IsShortNF] (h3 : IsUnit (3 : R)) {x y : K}
    (hx : aeval x W.Ψ₃ = 0) (hy : (W.baseChange K).toAffine.Equation x y) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y := by
  apply exists_integral_coordinates W h3 hx
  simpa [Affine.equation_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF] using hy

end VasiuICM.WeierstrassThreeDivisionIntegralCoordinates
#print axioms VasiuICM.WeierstrassThreeDivisionIntegralCoordinates.exists_integral_x
#print axioms VasiuICM.WeierstrassThreeDivisionIntegralCoordinates.exists_integral_coordinates
#print axioms VasiuICM.WeierstrassThreeDivisionIntegralCoordinates.exists_integral_coordinates_of_equation
