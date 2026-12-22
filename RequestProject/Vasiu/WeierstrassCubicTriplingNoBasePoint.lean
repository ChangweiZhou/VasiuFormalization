import RequestProject.Vasiu.WeierstrassCubicTriplingCoordinates
import RequestProject.Vasiu.WeierstrassCubicTriplingCoprime
import Mathlib.Tactic.FieldSimp

/-! # No common Y/Z zero for the actual homogeneous tripling tuple

The degree-nine forms are checked at every field-valued nonzero homogeneous
point of the cubic. The affine case uses the explicit integral Bézout
identity; the point at infinity uses the actual degree-nine leading terms.
This lemma is used on homogeneous-prime quotient fields to prove a cover
of the actual source Proj over arbitrary coefficient rings.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

variable {K : Type*} [Field K]

theorem hy_hz_ne_zero (a1 a3 x y z : K)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hF : y ^ 2 * z + a1 * x * y * z + a3 * y * z ^ 2 = x ^ 3)
    (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    hy a1 a3 x y z ≠ 0 ∨ hz a1 a3 x y z ≠ 0 := by
  by_cases hz0 : z = 0
  · have hx0 : x = 0 := by
      have hx3 : x ^ 3 = 0 := by simpa [hz0] using! hF.symm
      exact eq_zero_of_pow_eq_zero hx3
    have hy0 : y ≠ 0 := by simpa [hx0, hz0] using! hpoint
    left
    simpa [hx0, hz0, hy_at_z_zero] using!
      mul_ne_zero (pow_ne_zero 7 hy0) (pow_ne_zero 2 hy0)
  · have heq : (y / z) ^ 2 + a1 * (x / z) * (y / z) + a3 * (y / z) =
        (x / z) ^ 3 := by
      field_simp
      linear_combination hF
    have hΩ := affine_cubic_relation a1 a3 (x / z) (y / z) heq
    have hc := tripling_psi3_y_isCoprime_of_relation a1 a3 (x / z)
      (TripleFormula.omegaPoly a1 a3 (x / z) (y / z)) hΔ hΩ
    have hY : hy a1 a3 x y z =
        z ^ 9 * TripleFormula.omegaPoly a1 a3 (x / z) (y / z) := by
      have h := hy_scale a1 a3 (x / z) (y / z) 1 z
      simpa [mul_div_cancel₀ _ hz0, hy_affine a1 a3 (x / z) (y / z) heq] using! h
    have hZ : hz a1 a3 x y z =
        z ^ 9 * TripleFormula.psi3 a1 a3 (x / z) ^ 3 := by
      have h := hz_scale a1 a3 (x / z) (y / z) 1 z
      simpa [mul_div_cancel₀ _ hz0, hz_affine a1 a3 (x / z) (y / z) heq] using! h
    rcases hc.ne_zero_or_ne_zero with hpsi | homega
    · right
      rw [hZ]
      exact mul_ne_zero (pow_ne_zero 9 hz0) (pow_ne_zero 3 hpsi)
    · left
      rw [hY]
      exact mul_ne_zero (pow_ne_zero 9 hz0) homega

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.hy_hz_ne_zero
