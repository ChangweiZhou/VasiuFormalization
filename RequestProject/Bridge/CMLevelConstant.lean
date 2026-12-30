import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Monotone.Basic

/-!
# One constant for all levels

If for every level `N ≥ 1` the set `C N` of admissible constants is finite and nonempty, and
`C N' ⊆ C N` whenever `N ∣ N'`, then one constant is admissible at every level. This is the
pigeonhole step of the CM main theorem: the scaling `c` with `σ` acting as `z ↦ c z` on the
torsion of level `N` exists for each `N`, lies in a finite set, and the sets decrease.
-/

namespace VasiuICM.TauCetiBridge.LevelConstant

/-- A decreasing sequence of finite nonempty sets has a common point. -/
theorem exists_mem_iInter_of_antitone {X : Type*} (C : ℕ → Set X) (hfin : ∀ n, (C n).Finite)
    (hne : ∀ n, (C n).Nonempty) (hanti : Antitone C) : ∃ x, ∀ n, x ∈ C n := by
  classical
  -- the cardinalities decrease, so they are eventually constant
  have hcard : Antitone fun n ↦ (hfin n).toFinset.card := fun m n hmn ↦
    Finset.card_le_card (Set.Finite.toFinset_subset_toFinset.2 (hanti hmn))
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n ≥ n₀, (hfin n).toFinset.card = (hfin n₀).toFinset.card := by
    by_contra h
    push Not at h
    -- strictly decreasing infinitely often contradicts well-foundedness
    have : ∀ k : ℕ, ∃ n, (hfin n).toFinset.card + k ≤ (hfin 0).toFinset.card := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨n', hn', hne'⟩ := h n
        have h1 : (hfin n').toFinset.card ≤ (hfin n).toFinset.card := hcard hn'
        have h2 : (hfin n').toFinset.card ≠ (hfin n).toFinset.card := hne'
        exact ⟨n', by omega⟩
    obtain ⟨n, hn⟩ := this ((hfin 0).toFinset.card + 1)
    omega
  obtain ⟨x, hx⟩ := hne n₀
  refine ⟨x, fun n ↦ ?_⟩
  rcases le_total n n₀ with h | h
  · exact hanti h hx
  · have hsub : C n ⊆ C n₀ := hanti h
    have heq : (hfin n).toFinset = (hfin n₀).toFinset :=
      Finset.eq_of_subset_of_card_le (Set.Finite.toFinset_subset_toFinset.2 hsub)
        (hn₀ n h).ge
    have : C n = C n₀ := by
      rw [← Set.Finite.coe_toFinset (hfin n), heq, Set.Finite.coe_toFinset]
    rw [this]; exact hx

/-- **One constant for all levels.** -/
theorem exists_forall_level {X : Type*} (C : ℕ → Set X) (hfin : ∀ N, (C N).Finite)
    (hne : ∀ N, 0 < N → (C N).Nonempty) (hdvd : ∀ N N', N ∣ N' → C N' ⊆ C N) :
    ∃ x, ∀ N, 0 < N → x ∈ C N := by
  obtain ⟨x, hx⟩ := exists_mem_iInter_of_antitone (fun n ↦ C (n + 1).factorial)
    (fun n ↦ hfin _) (fun n ↦ hne _ (Nat.factorial_pos _))
    (fun m n hmn ↦ hdvd _ _ (Nat.factorial_dvd_factorial (by omega)))
  refine ⟨x, fun N hN ↦ hdvd N _ (Nat.dvd_factorial hN (by omega : N ≤ N + 1)) (hx N)⟩

end VasiuICM.TauCetiBridge.LevelConstant
