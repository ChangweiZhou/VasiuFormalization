import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (m : Ideal A)

def idealPowerQuotientStep (n : ℕ) : (A ⧸ m^(n+1)) →+* (A ⧸ m^n) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))

theorem idealPowerQuotientStep_mk (n : ℕ) (x : A) :
    idealPowerQuotientStep A m n (Ideal.Quotient.mk (m^(n+1)) x) =
      Ideal.Quotient.mk (m^n) x := rfl

theorem idealPowerQuotientStep_surjective (n : ℕ) :
    Function.Surjective (idealPowerQuotientStep A m n) := Ideal.Quotient.factor_surjective _

theorem idealPowerQuotientStep_mem_image (n : ℕ) (x : A) :
    Ideal.Quotient.mk (m^(n+1)) x ∈ Ideal.map (Ideal.Quotient.mk (m^(n+1))) (m^n) ↔
      x ∈ m^n := by
  constructor
  · intro hx
    obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    have hd : x-b ∈ m^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,he,sub_self])
    have hd' : x-b ∈ m^n := (Ideal.pow_le_pow_right (Nat.le_succ n)) hd
    simpa only [sub_add_cancel] using! (m^n).add_mem hd' hb
  · exact Ideal.mem_map_of_mem _

theorem idealPowerQuotientStep_kernel (n : ℕ) :
    RingHom.ker (idealPowerQuotientStep A m n) =
      Ideal.map (Ideal.Quotient.mk (m^(n+1))) (m^n) := by
  ext x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (m^n) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,idealPowerQuotientStep_mem_image]

theorem idealPowerQuotientStep_kernel_mul_zero (n : ℕ) (hn : 1 ≤ n)
    (x y : RingHom.ker (idealPowerQuotientStep A m n)) :
    (x : A ⧸ m^(n+1)) * (y : A ⧸ m^(n+1)) = 0 := by
  have hx := (idealPowerQuotientStep_kernel A m n).le x.property
  have hy := (idealPowerQuotientStep_kernel A m n).le y.property
  obtain ⟨f,hf,hfx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  obtain ⟨g,hg,hgy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
  rw [← hfx,← hgy,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hfg : f*g ∈ m^(n+n) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  exact (Ideal.pow_le_pow_right (Nat.add_le_add_left hn n)) hfg

theorem idealPowerQuotientStep_kernel_annihilator (n : ℕ) (c : A) (hc : c ∈ m)
    (x : RingHom.ker (idealPowerQuotientStep A m n)) :
    Ideal.Quotient.mk (m^(n+1)) c * (x : A ⧸ m^(n+1)) = 0 := by
  have hx := (idealPowerQuotientStep_kernel A m n).le x.property
  obtain ⟨f,hf,hfx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  rw [← hfx,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_succ']
  exact Ideal.mul_mem_mul hc hf
end VasiuICM
