import RequestProject.Concrete.LocalizedIntegerArithmetic

set_option autoImplicit false
noncomputable section
namespace VasiuICM
open IsLocalRing
variable (p : ℕ) (hp : p.Prime)

theorem intLocalizedAt_prime_irreducible : Irreducible (p : IntLocalizedAt p hp) := by
  letI : CharZero (IntLocalizedAt p hp) := intLocalizedAt_charZero p hp
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (Nat.cast_ne_zero.mpr hp.ne_zero) (intLocalizedAt_maximalIdeal p hp)

theorem intLocalizedAt_prime_not_mem_maximal_sq :
    (p : IntLocalizedAt p hp) ∉ (maximalIdeal (IntLocalizedAt p hp)) ^ 2 := by
  letI : CharZero (IntLocalizedAt p hp) := intLocalizedAt_charZero p hp
  intro hm
  rw [intLocalizedAt_maximalIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  obtain ⟨a, ha⟩ := hm
  have h1 : (1 : IntLocalizedAt p hp) = p * a := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : IntLocalizedAt p hp) ≠ 0)
    simpa only [mul_one, pow_two, mul_assoc] using! ha
  exact (intLocalizedAt_prime_irreducible p hp).not_isUnit
    (isUnit_iff_dvd_one.mpr ⟨a, h1⟩)

theorem intLocalizedAt_prime_not_mem_maximal_pow :
    (p : IntLocalizedAt p hp) ∉ (maximalIdeal (IntLocalizedAt p hp)) ^ p := by
  intro hm
  exact intLocalizedAt_prime_not_mem_maximal_sq p hp
    (Ideal.pow_le_pow_right hp.two_le hm)
end VasiuICM
#print axioms VasiuICM.intLocalizedAt_prime_irreducible
#print axioms VasiuICM.intLocalizedAt_prime_not_mem_maximal_sq
#print axioms VasiuICM.intLocalizedAt_prime_not_mem_maximal_pow
