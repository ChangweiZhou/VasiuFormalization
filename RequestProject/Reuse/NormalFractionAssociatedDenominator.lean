import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An actual associated denominator prime produced from a nonzero class in
a principal quotient. Normality and locality are not needed for this step. -/
noncomputable section
namespace VasiuICM.NormalFractionSeparator
variable (A : Type*) [CommRing A] [IsNoetherianRing A]

theorem exists_associated_denominator_prime
    (a b : A) (hb : b ∉ Ideal.span {a}) :
    ∃ q : Ideal A, q.IsPrime ∧ ∃ c : A,
      c ∉ Ideal.span {a} ∧
      (∀ r : A, r ∈ q ↔ r * c ∈ Ideal.span {a}) ∧
      (∀ r : A, r * b ∈ Ideal.span {a} → r ∈ q) := by
  let J : Ideal A := Ideal.span {a}
  have hclass : Ideal.Quotient.mk J b ≠ 0 := by
    intro h
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A
    (Ideal.Quotient.mk J b) hclass
  obtain ⟨z, hz⟩ := (isAssociatedPrime_iff.mp hq).2
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hqc (r : A) : r ∈ q ↔ r * c ∈ J := by
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk J (r * c) = 0 ↔ r * c ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hc : c ∉ J := by
    intro hc
    have hone : (1 : A) ∈ q := (hqc 1).mpr (by simpa using! hc)
    exact hq.1.ne_top ((Ideal.eq_top_iff_one q).mpr hone)
  refine ⟨q, hq.1, c, hc, hqc, ?_⟩
  intro r hr
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk J (r * b) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

end VasiuICM.NormalFractionSeparator
#print axioms VasiuICM.NormalFractionSeparator.exists_associated_denominator_prime
