import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations

/-! Uniform Frobenius annihilation of the full Witt kernel of a nilpotent ideal in characteristic p. -/
noncomputable section
universe uA
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]

/-- The literal Witt quotient map detects coefficientwise ideal membership. -/
theorem wittQuotientKernel_coeff_mem (J : Ideal A) (w : WittVector p A)
    (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) (i : ℕ) :
    w.coeff i ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := congrArg (fun z : WittVector p (A ⧸ J) => z.coeff i) hw
  simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! h

/-- Any exponent dominating the ideal nilpotence degree annihilates the full Witt kernel. -/
theorem wittQuotientKernel_frobenius_iterate_zero_of_bound
    (J : Ideal A) (N e : ℕ) (hJ : J ^ N = ⊥) (he : N ≤ p ^ e)
    (w : WittVector p A) (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) :
    (WittVector.frobenius^[e]) w = 0 := by
  apply WittVector.ext
  intro i
  rw [WittVector.iterate_frobenius_coeff, WittVector.zero_coeff]
  have hpow : w.coeff i ^ (p ^ e) ∈ J ^ (p ^ e) :=
    Ideal.pow_mem_pow (wittQuotientKernel_coeff_mem p A J w hw i) (p ^ e)
  have hzero : w.coeff i ^ (p ^ e) ∈ J ^ N := Ideal.pow_le_pow_right he hpow
  rw [hJ] at hzero
  exact hzero

/-- The ideal nilpotence degree itself is a uniform Frobenius iteration bound. -/
theorem wittQuotientKernel_frobenius_iterate_zero
    (J : Ideal A) (N : ℕ) (hJ : J ^ N = ⊥)
    (w : WittVector p A) (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) :
    (WittVector.frobenius^[N]) w = 0 := by
  apply wittQuotientKernel_frobenius_iterate_zero_of_bound p A J N N hJ
  · exact (N.lt_pow_self (Fact.out : Nat.Prime p).one_lt).le
  · exact hw
end VasiuICM
