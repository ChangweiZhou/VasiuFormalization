import Mathlib

/-!
# Independence of order `3^k` lifts through trisection

Iteration 3, track B.  In an additive commutative group, if `P`, `Q` are independent of order
`3^(k+1)` (`mP + nQ = 0 → 3^(k+1) ∣ m, n`) and `3P' = P`, `3Q' = Q`, then `P'`, `Q'` are independent
of order `3^(k+2)`.  This is the group-theoretic half of the uniform step `Y(3ⁿ) → Y(3ⁿ⁺¹)`.
-/

namespace VasiuICM

/-- `P`, `Q` are independent of order `N`. -/
def IndepOfOrder {G : Type*} [AddCommGroup G] (N : ℤ) (P Q : G) : Prop :=
  ∀ m n : ℤ, m • P + n • Q = 0 → N ∣ m ∧ N ∣ n

theorem IndepOfOrder.lift {G : Type*} [AddCommGroup G] {k : ℕ} {P Q P' Q' : G}
    (h : IndepOfOrder (3 ^ (k + 1)) P Q) (hP : (3 : ℤ) • P' = P) (hQ : (3 : ℤ) • Q' = Q) :
    IndepOfOrder (3 ^ (k + 2)) P' Q' := by
  intro m n hmn
  have h1 : m • P + n • Q = 0 := by
    rw [← hP, ← hQ, smul_comm m, smul_comm n, ← smul_add, hmn, smul_zero]
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h m n h1
  -- `3^(k+1) a P' = 3^k a P`
  have h2 : (3 ^ k * a) • P + (3 ^ k * b) • Q = 0 := by
    rw [← hP, ← hQ, smul_smul, smul_smul]
    convert hmn using 3 <;> ring
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h _ _ h2
  have h3 : (3 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha : a = 3 * c := by
    apply mul_left_cancel₀ h3; rw [hc]; ring
  have hb : b = 3 * d := by
    apply mul_left_cancel₀ h3; rw [hd]; ring
  exact ⟨⟨c, by rw [ha]; ring⟩, ⟨d, by rw [hb]; ring⟩⟩

end VasiuICM
