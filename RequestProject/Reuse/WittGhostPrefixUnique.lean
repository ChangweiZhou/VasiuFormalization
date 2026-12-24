import RequestProject.Reuse.WittGhostRegularInjectivity

noncomputable section
namespace VasiuICM
variable (p : ℕ) (A : Type*) [CommRing A]

theorem wittGhost_prefix_unique (hp : IsRegular (p : A)) (c d : ℕ → A)
    (n : ℕ) (h : ∀ j ≤ n,
      (∑ i ∈ Finset.range (j+1), (p : A)^i * c i ^ (p^(j-i))) =
      ∑ i ∈ Finset.range (j+1), (p : A)^i * d i ^ (p^(j-i))) : c n = d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := h n le_rfl
    simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hn
    have hs : (∑ i ∈ Finset.range n, (p : A)^i * c i ^ (p^(n-i))) =
        ∑ i ∈ Finset.range n, (p : A)^i * d i ^ (p^(n-i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (fun j hj => h j (hj.trans (Nat.le_of_lt hi')))]
    rw [hs] at hn
    exact (hp.pow n).left (add_left_cancel hn)

end VasiuICM
