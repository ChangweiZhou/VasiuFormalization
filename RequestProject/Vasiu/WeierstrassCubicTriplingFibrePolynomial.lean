import RequestProject.Vasiu.WeierstrassCubicTriplingCoprime

/-! # The actual affine tripling fibre has a linear Y equation

The coefficient of Y in the existing Omega polynomial controls the actual
fibre above an affine section. Its unit is derived from the discriminant
and the marked section's existing D=2Y+a1X+a3 unit. These identities supply
the univariate presentation required by the trisection comparison.
-/
namespace VasiuICM.WeierstrassCubic.Tripling
open TripleFormula PolyNormalForm
universe u
variable {A : Type u} [CommRing A]

def omegaYCoefficient (a1 a3 x : A) : A :=
  -a1 ^ 5 * a3 ^ 3 * x ^ 5 - 5 * a1 ^ 4 * a3 ^ 4 * x ^ 4 -
    10 * a1 ^ 3 * a3 ^ 5 * x ^ 3 - 13 * a1 ^ 3 * a3 ^ 3 * x ^ 6 -
    11 * a1 ^ 2 * a3 ^ 6 * x ^ 2 - 39 * a1 ^ 2 * a3 ^ 4 * x ^ 5 + a1 ^ 2 * x ^ 11 -
    7 * a1 * a3 ^ 7 * x - 30 * a1 * a3 ^ 5 * x ^ 4 - 66 * a1 * a3 ^ 3 * x ^ 7 +
    11 * a1 * a3 * x ^ 10 - 2 * a3 ^ 8 - 5 * a3 ^ 6 * x ^ 3 -
    111 * a3 ^ 4 * x ^ 6 + 55 * a3 ^ 2 * x ^ 9 + x ^ 12

def omegaConstant (a1 a3 x : A) : A := omegaPoly a1 a3 x 0

theorem omega_linear (a1 a3 x y : A) :
    omegaPoly a1 a3 x y = omegaYCoefficient a1 a3 x * y + omegaConstant a1 a3 x := by
  simp only [omegaConstant, omegaYCoefficient, omegaPoly, OMEGA,
    ev4, ev3, ev2, ev1, peval]
  push_cast
  ring

theorem omega_linear_D (a1 a3 x : A) :
    2 * omegaConstant a1 a3 x + a1 * npoly a1 a3 x * psi3 a1 a3 x +
      a3 * psi3 a1 a3 x ^ 3 = omegaYCoefficient a1 a3 x * (a1 * x + a3) := by
  simp only [omegaConstant, omegaYCoefficient, omegaPoly, OMEGA,
    ev4, ev3, ev2, ev1, peval, npoly, psi3]
  push_cast
  ring

theorem omega_coefficient_discriminant (a1 a3 x : A) :
    omegaYCoefficient a1 a3 x ^ 2 *
        (4 * x ^ 3 + a1 ^ 2 * x ^ 2 + 2 * a1 * a3 * x + a3 ^ 2) =
      (a1 * npoly a1 a3 x * psi3 a1 a3 x + a3 * psi3 a1 a3 x ^ 3) ^ 2 +
        4 * npoly a1 a3 x ^ 3 := by
  unfold omegaYCoefficient npoly psi3
  ring

/-- The division denominator is already a unit on the actual X-fibre equation. -/
theorem psi_isUnit_of_fibre_X (a1 a3 x p : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hN : npoly a1 a3 x = p * psi3 a1 a3 x ^ 2) : IsUnit (psi3 a1 a3 x) := by
  obtain ⟨u, v, h⟩ := tripling_psi3_npoly_isCoprime a1 a3 x hΔ
  apply IsUnit.of_mul_eq_one (u + v * p * psi3 a1 a3 x)
  rw [hN] at h
  linear_combination h

/-- The existing marked D unit makes the actual linear coefficient invertible. -/
theorem omegaYCoefficient_isUnit_of_fibre_X (a1 a3 x p q : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
    (hD : IsUnit (2 * q + a1 * p + a3))
    (hN : npoly a1 a3 x = p * psi3 a1 a3 x ^ 2) :
    IsUnit (omegaYCoefficient a1 a3 x) := by
  have hψ := psi_isUnit_of_fibre_X a1 a3 x p hΔ hN
  have he : omegaYCoefficient a1 a3 x ^ 2 *
      (4 * x ^ 3 + a1 ^ 2 * x ^ 2 + 2 * a1 * a3 * x + a3 ^ 2) =
        (2 * q + a1 * p + a3) ^ 2 * psi3 a1 a3 x ^ 6 := by
    rw [omega_coefficient_discriminant, hN]
    linear_combination -4 * psi3 a1 a3 x ^ 6 * hP
  have h := (hD.pow 2).mul (hψ.pow 6)
  rw [← he] at h
  have h2 := isUnit_of_mul_isUnit_left h
  rw [pow_two] at h2
  exact isUnit_of_mul_isUnit_left h2

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.omega_coefficient_discriminant
#print axioms VasiuICM.WeierstrassCubic.Tripling.omegaYCoefficient_isUnit_of_fibre_X
