import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis

/-!
# Rational matrices normalising `GL₂(ℤ_p)`

A rational number is `p`-integral when it is `0` or has nonnegative `p`-adic valuation.
If `q ∈ GL₂(ℚ)` and the matrices `q⁻¹ E₁₂ q` and `q⁻¹ E₂₁ q` are `p`-integral, then
`q = p ^ a q'` with `q'` and `q'⁻¹` both `p`-integral.
-/

namespace VasiuICM.RationalPIntegral

variable (p : ℕ) [Fact p.Prime]

/-- `x` is `p`-integral. -/
def PInt (x : ℚ) : Prop := x = 0 ∨ 0 ≤ padicValRat p x

theorem pInt_zero : PInt p 0 := Or.inl rfl

theorem pInt_mul {x y : ℚ} (hx : PInt p x) (hy : PInt p y) : PInt p (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  rcases hy with rfl | hy
  · left; simp
  by_cases h0 : x = 0
  · left; simp [h0]
  by_cases h1 : y = 0
  · left; simp [h1]
  right; rw [padicValRat.mul h0 h1]; omega

theorem pInt_add {x y : ℚ} (hx : PInt p x) (hy : PInt p y) : PInt p (x + y) := by
  by_cases hs : x + y = 0
  · left; exact hs
  right
  rcases hx with rfl | hx
  · simp only [zero_add] at hs ⊢; rcases hy with rfl | hy
    · simp at hs
    · exact hy
  rcases hy with rfl | hy
  · simp only [add_zero] at hs ⊢; exact hx
  exact le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hs)

theorem pInt_neg {x : ℚ} (hx : PInt p x) : PInt p (-x) := by
  rcases hx with rfl | hx
  · left; simp
  right; rwa [padicValRat.neg]

theorem pInt_sub {x y : ℚ} (hx : PInt p x) (hy : PInt p y) : PInt p (x - y) := by
  rw [sub_eq_add_neg]; exact pInt_add p hx (pInt_neg p hy)

theorem pInt_intCast (n : ℤ) : PInt p n := by
  by_cases h : n = 0
  · left; simp [h]
  right; rw [padicValRat.of_int]; exact Int.natCast_nonneg _

/-- A `p`-adic unit integer divides out. -/
theorem pInt_of_mul_unit {x : ℚ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (h : PInt p (c * x)) :
    PInt p x := by
  by_cases hx : x = 0
  · left; exact hx
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h0; apply hc; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  rcases h with h | h
  · exact absurd h (mul_ne_zero hc0 hx)
  right
  rw [padicValRat.mul hc0 hx, padicValRat.of_int] at h
  have : padicValInt p c = 0 := padicValInt.eq_zero_of_not_dvd hc
  rw [this] at h; simpa using h

theorem pInt_matrix_mul {A B : Matrix (Fin 2) (Fin 2) ℚ} (hA : ∀ i j, PInt p (A i j))
    (hB : ∀ i j, PInt p (B i j)) (i j : Fin 2) : PInt p ((A * B) i j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact pInt_add p (pInt_mul p (hA _ _) (hB _ _)) (pInt_mul p (hA _ _) (hB _ _))

/-- **The normaliser lemma.** -/
theorem exists_pPower_normalize (q qi : Matrix (Fin 2) (Fin 2) ℚ) (hqq : q * qi = 1)
    (hint : ∀ i j k l, PInt p (qi k i * q j l)) :
    ∃ a : ℤ, (∀ i j, PInt p ((p : ℚ) ^ (-a) * q i j)) ∧ (∀ i j, PInt p ((p : ℚ) ^ a * qi i j)) := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_mul] at hqq
    have := congrFun (congrFun hqq 0) 0; simp at this
  obtain ⟨j0, l0, hne⟩ : ∃ j l, q j l ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hq0 (Matrix.ext hcon)
  -- an entry of minimal valuation
  let S : Finset (Fin 2 × Fin 2) := Finset.univ.filter fun x => q x.1 x.2 ≠ 0
  have hS : S.Nonempty := ⟨(j0, l0), by simp [S, hne]⟩
  obtain ⟨⟨j1, l1⟩, hm, hmin⟩ := S.exists_min_image (fun x => padicValRat p (q x.1 x.2)) hS
  have hne1 : q j1 l1 ≠ 0 := by simpa [S] using hm
  let a := padicValRat p (q j1 l1)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨a, fun i j => ?_, fun i j => ?_⟩
  · by_cases hz : q i j = 0
    · left; simp [hz]
    right
    rw [padicValRat.mul (zpow_ne_zero _ hp0) hz, padicValRat.zpow, padicValRat.self hp1]
    have := hmin (i, j) (by simp [S, hz])
    simp only at this
    simp only [mul_one]; change -a + padicValRat p (q i j) ≥ 0 at *; omega
  · by_cases hz : qi i j = 0
    · left; simp [hz]
    right
    rw [padicValRat.mul (zpow_ne_zero _ hp0) hz, padicValRat.zpow, padicValRat.self hp1]
    rcases hint j j1 i l1 with h | h
    · exact absurd h (mul_ne_zero hz hne1)
    rw [padicValRat.mul hz hne1] at h
    simp only [mul_one]; change 0 ≤ a + padicValRat p (qi i j); omega

/-- The elementary matrix `E_{ij}`. -/
def elem (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem conj_elem_apply (q qi : Matrix (Fin 2) (Fin 2) ℚ) (i j k l : Fin 2) :
    (qi * elem i j * q) k l = qi k i * q j l := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, elem, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem elem_mul (i j l : Fin 2) : elem i j * elem j l = elem i l := by
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, elem, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases a <;> fin_cases b <;> simp

/-- The four elementary conjugates are integral once the two off-diagonal ones are. -/
theorem pInt_all_of_offDiagonal (q qi : Matrix (Fin 2) (Fin 2) ℚ) (hqq : q * qi = 1)
    (h12 : ∀ k l, PInt p ((qi * elem 0 1 * q) k l))
    (h21 : ∀ k l, PInt p ((qi * elem 1 0 * q) k l)) :
    ∀ i j k l, PInt p (qi k i * q j l) := by
  have hprod : ∀ i j l, (qi * elem i j * q) * (qi * elem j l * q) = qi * elem i l * q := by
    intro i j l
    calc (qi * elem i j * q) * (qi * elem j l * q)
        = qi * elem i j * (q * qi) * elem j l * q := by simp only [Matrix.mul_assoc]
      _ = qi * elem i l * q := by rw [hqq, Matrix.mul_one, Matrix.mul_assoc qi, elem_mul]
  have h11 : ∀ k l, PInt p ((qi * elem 0 0 * q) k l) := by
    intro k l; rw [← hprod 0 1 0]; exact pInt_matrix_mul p h12 h21 k l
  have h22 : ∀ k l, PInt p ((qi * elem 1 1 * q) k l) := by
    intro k l; rw [← hprod 1 0 1]; exact pInt_matrix_mul p h21 h12 k l
  intro i j k l
  rw [← conj_elem_apply]
  fin_cases i <;> fin_cases j
  · exact h11 k l
  · exact h12 k l
  · exact h21 k l
  · exact h22 k l

end VasiuICM.RationalPIntegral
#print axioms VasiuICM.RationalPIntegral.exists_pPower_normalize
#print axioms VasiuICM.RationalPIntegral.pInt_all_of_offDiagonal
