import RequestProject.Reuse.WittRestrictedNilpotentIdeal
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]

theorem wittRestrictedIdeal_lift_finite_tail (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A) (w : WittVector p B) (hw : ∀ n, w.coeff n ∈ Ideal.map f J)
    (ht : ∃ M : ℕ, ∀ n ≥ M, w.coeff n = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧ WittVector.map f u = w := by
  classical
  have hl (n : ℕ) : ∃ a : A, a ∈ J ∧ f a = w.coeff n :=
    (Ideal.mem_map_iff_of_surjective f hf).mp (hw n)
  choose g hg he using hl
  obtain ⟨M,hM⟩ := ht
  let u : WittVector p A := WittVector.mk p (fun n => if n<M then g n else 0)
  refine ⟨u,?_,?_⟩
  · apply wittRestrictedIdeal_mem_of_finite_support
    · intro n
      change (if n<M then g n else 0) ∈ J
      split_ifs
      · exact hg n
      · exact J.zero_mem
    · refine ⟨M,?_⟩
      intro n hn
      change (if n<M then g n else 0) = 0
      simp [Nat.not_lt_of_ge hn]
  · apply WittVector.ext
    intro n
    change f (if n<M then g n else 0) = w.coeff n
    by_cases hn : n<M
    · rw [if_pos hn,he]
    · rw [if_neg hn,map_zero]
      exact (hM n (Nat.le_of_not_gt hn)).symm
end VasiuICM
