import RequestProject.Vasiu.WeierstrassCubicTriangularCoordinateEquation
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! # Recovering the transformed curve from its actual quotient map

The five original Weierstrass coefficients are forced by the vanishing
polynomial-pair remainder. The scale is a unit, so no characteristic or
reducedness hypothesis is needed to cancel its powers.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial
universe u
variable {A : Type u} [CommRing A]

private theorem unit_power_coefficient (u : Aˣ) (k n : ℕ) (a z : A)
    (h : (u : A) ^ k * ((u : A) ^ n * a - z) = 0) :
    a = (↑u⁻¹ : A) ^ n * z := by
  have hz : (u : A) ^ n * a = z := sub_eq_zero.mp
    ((u.isUnit.pow k).mul_left_cancel (by simpa only [mul_zero] using! h))
  calc
    a = (↑u⁻¹ : A) ^ n * ((u : A) ^ n * a) := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    _ = (↑u⁻¹ : A) ^ n * z := by rw [hz]

variable (W W' : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

theorem variableChange_eq_of_triangular_remainder
    (hp : triangularCubicRemainderP W W' v.r ((v.u : A) ^ 2) v.t
      ((v.u : A) ^ 2 * v.s) ((v.u : A) ^ 3) = 0)
    (hq : triangularCubicRemainderQ W W' v.r ((v.u : A) ^ 2) v.t
      ((v.u : A) ^ 2 * v.s) ((v.u : A) ^ 3) = 0) : v • W' = W := by
  have hp0 := congrArg (fun p : A[X] => p.coeff 0) hp
  have hp1 := congrArg (fun p : A[X] => p.coeff 1) hp
  have hp2 := congrArg (fun p : A[X] => p.coeff 2) hp
  have hq0 := congrArg (fun p : A[X] => p.coeff 0) hq
  have hq1 := congrArg (fun p : A[X] => p.coeff 1) hq
  simp only [triangularCubicRemainderP, coeff_add, coeff_C_mul,
    coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hp0 hp1 hp2
  simp only [triangularCubicRemainderQ, coeff_add, coeff_C_mul,
    coeff_X, coeff_C, coeff_zero] at hq0 hq1
  norm_num at hp0 hp1 hp2 hq0 hq1
  have h1 : W.a₁ = (↑v.u⁻¹ : A) * (W'.a₁ + 2 * v.s) := by
    have h : (v.u : A) ^ 5 * ((v.u : A) ^ 1 * W.a₁ - (W'.a₁ + 2 * v.s)) = 0 := by
      linear_combination -hq1
    simpa only [pow_one] using! unit_power_coefficient v.u 5 1 W.a₁ _ h
  have h2 : W.a₂ = (↑v.u⁻¹ : A) ^ 2 *
      (W'.a₂ - v.s * W'.a₁ + 3 * v.r - v.s ^ 2) := by
    apply unit_power_coefficient v.u 4 2
    linear_combination hp2
  have h3 : W.a₃ = (↑v.u⁻¹ : A) ^ 3 *
      (W'.a₃ + v.r * W'.a₁ + 2 * v.t) := by
    apply unit_power_coefficient v.u 3 3
    linear_combination -hq0
  have h4 : W.a₄ = (↑v.u⁻¹ : A) ^ 4 *
      (W'.a₄ - v.s * W'.a₃ + 2 * v.r * W'.a₂ -
        (v.t + v.r * v.s) * W'.a₁ + 3 * v.r ^ 2 - 2 * v.s * v.t) := by
    apply unit_power_coefficient v.u 2 4
    linear_combination hp1
  have h6 : W.a₆ = (↑v.u⁻¹ : A) ^ 6 *
      (W'.a₆ + v.r * W'.a₄ + v.r ^ 2 * W'.a₂ + v.r ^ 3 -
        v.t * W'.a₃ - v.t ^ 2 - v.r * v.t * W'.a₁) := by
    apply unit_power_coefficient v.u 0 6
    linear_combination hp0
  exact WeierstrassCurve.ext h1.symm h2.symm h3.symm h4.symm h6.symm

theorem variableChange_eq_of_actual_affine_coordinates
    (f : AffineCoordinateRing W' →+* AffineCoordinateRing W)
    (hf : ∀ a, f (algebraMap A (AffineCoordinateRing W') a) =
      algebraMap A (AffineCoordinateRing W) a)
    (hx : f (affineX W') = algebraMap A (AffineCoordinateRing W) v.r +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2) * affineX W)
    (hy : f (affineY W') = algebraMap A (AffineCoordinateRing W) v.t +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2 * v.s) * affineX W +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 3) * affineY W) :
    v • W' = W := by
  obtain ⟨hp, hq⟩ := triangular_coordinates_remainder_zero W W' f hf v.r
    ((v.u : A) ^ 2) v.t ((v.u : A) ^ 2 * v.s) ((v.u : A) ^ 3) hx hy
  exact variableChange_eq_of_triangular_remainder W W' v hp hq

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.variableChange_eq_of_actual_affine_coordinates
