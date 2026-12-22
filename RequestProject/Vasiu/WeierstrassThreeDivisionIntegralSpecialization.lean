import RequestProject.Vasiu.WeierstrassThreeDivisionIntegralCoordinates
import RequestProject.Vasiu.WeierstrassCuspidalThreeDivisionSpecialization

/-! Integral specialization from actual fraction-field three-division points.
Both integral polynomial equations are derived by fraction-field injection;
no integral-root or integral-equation input is supplied by the caller.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassThreeDivisionIntegralSpecialization
open WeierstrassCurve Polynomial
open VasiuICM.WeierstrassThreeDivisionIntegralCoordinates
open VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Actual integral coordinate lifts satisfy the original equations over R. -/
theorem exists_integral_point (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : IsUnit (3 : R)) {x y : K}
    (hx : aeval x W.Ψ₃ = 0) (hy : (W.baseChange K).toAffine.Equation x y) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      W.Ψ₃.eval xR = 0 ∧ W.toAffine.Equation xR yR := by
  obtain ⟨xR, yR, hxR, hyR⟩ := exists_integral_coordinates_of_equation W h3 hx hy
  have hxI : W.Ψ₃.eval xR = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero]
    calc
      algebraMap R K (W.Ψ₃.eval xR) = aeval (algebraMap R K xR) W.Ψ₃ :=
        (Polynomial.eval₂_at_apply (algebraMap R K) xR).symm
      _ = 0 := by simpa only [hxR] using! hx
  have hyI : W.toAffine.Equation xR yR := by
    apply (Affine.map_equation (W := W.toAffine) (f := algebraMap R K)
      (IsFractionRing.injective R K) xR yR).mp
    simpa only [hxR, hyR] using! hy
  exact ⟨xR, yR, hxR, hyR, hxI, hyI⟩

/-- Under actual cuspidal coefficient reduction the original fraction-field
point has integral lifts both in the maximal ideal. This does not exclude
such specialization or claim good reduction. -/
theorem exists_integral_point_in_maximalIdeal (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : IsUnit (3 : R))
    (hA : W.a₄ ∈ IsLocalRing.maximalIdeal R)
    (hB : W.a₆ ∈ IsLocalRing.maximalIdeal R) {x y : K}
    (hx : aeval x W.Ψ₃ = 0) (hy : (W.baseChange K).toAffine.Equation x y) :
    ∃ xR yR : R, algebraMap R K xR = x ∧ algebraMap R K yR = y ∧
      xR ∈ IsLocalRing.maximalIdeal R ∧ yR ∈ IsLocalRing.maximalIdeal R := by
  obtain ⟨xR, yR, hxR, hyR, hxI, hyI⟩ := exists_integral_point W h3 hx hy
  have h3res : (3 : IsLocalRing.ResidueField R) ≠ 0 := by
    have hu := h3.map (IsLocalRing.residue R)
    rw [show IsLocalRing.residue R (3 : R) = (3 : IsLocalRing.ResidueField R) from
      map_natCast (IsLocalRing.residue R) 3] at hu
    exact hu.ne_zero
  have hm := short_threeDivision_coordinates_mem_maximalIdeal W h3res hA hB hxI hyI
  exact ⟨xR, yR, hxR, hyR, hm.1, hm.2⟩

end VasiuICM.WeierstrassThreeDivisionIntegralSpecialization
#print axioms VasiuICM.WeierstrassThreeDivisionIntegralSpecialization.exists_integral_point
#print axioms VasiuICM.WeierstrassThreeDivisionIntegralSpecialization.exists_integral_point_in_maximalIdeal
