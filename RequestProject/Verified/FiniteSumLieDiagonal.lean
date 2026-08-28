import Mathlib.Algebra.Lie.Basic

/-! A generic finite-sum bracket lemma used by the source's slotwise tensor action. -/

universe u v

/-- A bracket of two finite sums reduces to the diagonal when all off-diagonal
brackets vanish. -/
theorem Finset.lie_sum_eq_sum_lie_diagonal
    {L : Type u} [LieRing L] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (f g h : ι → L)
    (hdiag : ∀ i, ⁅f i, g i⁆ = h i)
    (hoff : ∀ i j, i ≠ j → ⁅f i, g j⁆ = 0) :
    ⁅∑ i, f i, ∑ j, g j⁆ = ∑ i, h i := by
  rw [sum_lie_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hdiag i]
  apply Finset.sum_eq_single i
  · intro j hj hji
    exact hoff i j (Ne.symm hji)
  · simp
