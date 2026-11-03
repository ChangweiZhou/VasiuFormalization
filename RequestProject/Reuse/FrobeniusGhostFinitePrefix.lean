import RequestProject.Reuse.FrobeniusGhostNextDivisibility

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (σ : A →+* A)

theorem frobeniusGhost_finite_prefix
    (hσ : ∀ a : A, (p : A) ∣ σ a - a^p) (x : A) (n : ℕ) :
    ∃ c : ℕ → A, ∀ j ≤ n,
      σ^[j] x = ∑ i ∈ Finset.range (j+1), (p : A)^i * c i ^ (p^(j-i)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => x, ?_⟩
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨z, hz⟩ := frobeniusGhost_next_dvd A p σ hσ n x c (hc n le_rfl)
    refine ⟨Function.update c (n+1) z, ?_⟩
    intro j hj
    by_cases he : j = n+1
    · subst j
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, pow_one, Function.update_self]
      have hs : (∑ i ∈ Finset.range (n+1), (p : A)^i *
          Function.update c (n+1) z i ^ (p^(n+1-i))) =
          ∑ i ∈ Finset.range (n+1), (p : A)^i * c i ^ (p^(n+1-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi))]
      rw [hs]
      exact (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
    · have hjn : j ≤ n := by omega
      rw [hc j hjn]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≠ n+1 := by have := Finset.mem_range.mp hi; omega
      rw [Function.update_of_ne hin]

end VasiuICM
