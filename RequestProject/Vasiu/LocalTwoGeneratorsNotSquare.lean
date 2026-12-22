import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

noncomputable section
open IsLocalRing
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem local_two_generators_not_mem_square (x y : A)
    (hm : maximalIdeal A = Ideal.span {x, y})
    (hh : (maximalIdeal A).height = 2) : x ∉ maximalIdeal A ^ 2 := by
  intro hx
  have hle : maximalIdeal A ≤ Ideal.span {y} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (maximalIdeal A).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top).ge
    rw [smul_eq_mul, ← pow_two]
    calc
      maximalIdeal A = Ideal.span {x, y} := hm
      _ ≤ Ideal.span {y} ⊔ maximalIdeal A ^ 2 := by
        apply Ideal.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Submodule.mem_sup_right hx
        · exact Submodule.mem_sup_left (Ideal.subset_span hz)
  have hy : y ∈ maximalIdeal A := by
    rw [hm]
    exact Ideal.subset_span (by simp)
  have heq : maximalIdeal A = Ideal.span {y} :=
    le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  have hgen : (maximalIdeal A).spanFinrank ≤ 1 := by
    rw [heq]
    simpa using! Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton y)
  have hb := (Ideal.height_le_spanFinrank (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top).trans
    (show ((maximalIdeal A).spanFinrank : ℕ∞) ≤ 1 from Nat.cast_le.mpr hgen)
  rw [hh] at hb
  norm_num at hb
end VasiuICM
#print axioms VasiuICM.local_two_generators_not_mem_square
