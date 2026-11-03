import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (R : Type*) [CommRing R] (ι : Type*)

theorem polynomialDerivativeAtZero_power (v : ι) (f : MvPolynomial ι R)
    (hf : constantCoeff f = 0) (r : ℕ) (hr : 2 ≤ r) :
    constantCoeff (pderiv v (f^r)) = 0 := by
  rw [pderiv_pow,map_mul,map_mul,map_pow,hf,zero_pow (Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hr)),mul_zero,zero_mul]
end VasiuICM
