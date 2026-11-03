import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

noncomputable section
open IsLocalRing
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem local_single_generator_not_mem_square (x : A)
    (hm : maximalIdeal A = Ideal.span {x})
    (hh : (maximalIdeal A).height = 1) : x ∉ maximalIdeal A ^ 2 := by
  intro hx
  have hle : maximalIdeal A ≤ (⊥ : Ideal A) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (maximalIdeal A).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top).ge
    rw [bot_sup_eq, smul_eq_mul, ← pow_two]
    calc
      maximalIdeal A = Ideal.span {x} := hm
      _ ≤ maximalIdeal A ^ 2 := (Ideal.span_singleton_le_iff_mem _).mpr hx
  have heq : maximalIdeal A = ⊥ := le_bot_iff.mp hle
  rw [heq, Ideal.height_bot] at hh
  norm_num at hh
end VasiuICM
#print axioms VasiuICM.local_single_generator_not_mem_square
