import RequestProject.Reuse.FrobeniusGhostStepDivisibility

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (σ : A →+* A)

theorem frobeniusGhost_next_dvd
    (hσ : ∀ a : A, (p : A) ∣ σ a - a^p) (n : ℕ) (x : A) (c : ℕ → A)
    (hc : σ^[n] x = ∑ i ∈ Finset.range (n+1), (p : A)^i * c i ^ (p^(n-i))) :
    (p : A)^(n+1) ∣ σ^[n+1] x -
      ∑ i ∈ Finset.range (n+1), (p : A)^i * c i ^ (p^(n+1-i)) := by
  have hs := congrArg σ hc
  simp only [map_sum, map_mul, map_pow, map_natCast] at hs
  rw [Function.iterate_succ_apply', hs, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [← mul_sub]
  exact frobeniusGhost_term_dvd A p σ hσ n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (c i)

end VasiuICM
