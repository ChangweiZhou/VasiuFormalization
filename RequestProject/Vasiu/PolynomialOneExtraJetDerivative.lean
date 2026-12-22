import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations

/-! One extra polynomial jet suffices to differentiate at the lower precision.
Uses the native divisibility theorem, in arbitrary characteristic.
New adapter; focused verification recorded separately. -/
namespace VasiuICM.PolynomialJet
variable {K : Type*} [CommRing K]

noncomputable def xPowerIdeal (K : Type*) [CommRing K] (N : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(Polynomial.X : Polynomial K) ^ N}

theorem derivative_mem_xPowerIdeal (N : ℕ) {p : Polynomial K}
    (hp : p ∈ xPowerIdeal K (N + 1)) :
    Polynomial.derivative p ∈ xPowerIdeal K N := by
  apply Ideal.mem_span_singleton.mpr
  have h := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
    (Ideal.mem_span_singleton.mp hp)
  simpa only [Nat.add_one_sub_one] using! h

theorem derivative_mem_parameterIdealPower (N : ℕ) {p : Polynomial K}
    (hp : p ∈ (Ideal.span {(Polynomial.X : Polynomial K)}) ^ (N + 1)) :
    Polynomial.derivative p ∈ (Ideal.span {(Polynomial.X : Polynomial K)}) ^ N := by
  rw [Ideal.span_singleton_pow] at hp ⊢
  exact derivative_mem_xPowerIdeal N hp

theorem derivative_quotient_congr (N : ℕ) {p q : Polynomial K}
    (h : Ideal.Quotient.mk (xPowerIdeal K (N + 1)) p =
      Ideal.Quotient.mk (xPowerIdeal K (N + 1)) q) :
    Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p) =
      Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative q) := by
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.derivative_sub]
  exact derivative_mem_xPowerIdeal N (Ideal.Quotient.eq.mp h)

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.derivative_mem_parameterIdealPower
#print axioms VasiuICM.PolynomialJet.derivative_quotient_congr

