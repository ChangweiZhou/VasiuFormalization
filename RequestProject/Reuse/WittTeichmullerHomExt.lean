import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k

theorem wittTeichmullerHom_ext (f g : W →+* W)
    (h : ∀ a : k, f (WittVector.teichmuller p a) = g (WittVector.teichmuller p a)) : f = g := by
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply WittVector.ext
  intro n
  let I : Ideal W := Ideal.span {(p : W)^(n+1)}
  let q : W →+* W ⧸ I := Ideal.Quotient.mk I
  have hp : IsNilpotent (p : W ⧸ I) := by
    refine ⟨n+1, ?_⟩
    rw [← map_natCast q p, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : q.comp f = q.comp g := WittVector.eq_of_apply_teichmuller_eq
    (q.comp f) (q.comp g) hp (fun a => congrArg q (h a))
  have hz : f x - g x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (f x - g x) = 0
    rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun he x
  have hc := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero (f x - g x) (n+1)).mp hz n
    (Nat.lt_succ_self n)
  simpa only [WittVector.zero_coeff] using! hc

end VasiuICM
