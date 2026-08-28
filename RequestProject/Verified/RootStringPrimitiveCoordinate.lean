import RequestProject.Verified.RootMatrixOneParameter

/-!
# Primitive matrix coordinates from an integral root string

This file formalizes the first root-recovery step in Vasiu, Addenda and Errata
§AE.3: a nontrivial adjacent pair in an integral root string supplies a
primitive matrix coordinate for the root operator.  The higher-power vanishing
is proved from the root-string action formulas rather than stored as data.
-/

namespace VasiuICM

universe uR uN

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Selected adjacent pair in an integral root string in AE.3.**  In the
chosen basis, the selected input basis vector maps to a unit multiple of the
next vector, and that next vector is killed by the root operator.  These are
action formulas, not a primitive-coordinate conclusion. -/
structure IntegralRootStringAdjacentData (X : Matrix n n R) where
  row : n
  col : n
  offDiagonal : row ≠ col
  coefficient : R
  coefficient_isUnit : IsUnit coefficient
  selectedColumn : ∀ i, X i col = if i = row then coefficient else 0
  nextColumn : ∀ i, X i row = 0

namespace IntegralRootStringAdjacentData

/-- **Unit adjacent matrix entry supplied by an AE.3 integral root string.** -/
theorem selected_entry_isUnit {X : Matrix n n R}
    (D : IntegralRootStringAdjacentData X) :
    IsUnit (X D.row D.col) := by
  have h := D.selectedColumn D.row
  simp at h
  rw [h]
  exact D.coefficient_isUnit

/-- **The identity term vanishes in the selected off-diagonal coordinate.** -/
theorem identity_selected_entry_zero {X : Matrix n n R}
    (D : IntegralRootStringAdjacentData X) :
    (1 : Matrix n n R) D.row D.col = 0 := by
  simp [D.offDiagonal]

/-- **Higher root-operator powers vanish in the selected adjacent coordinate.**
After the first application the selected vector lies on the next basis vector,
which is killed by `X`. -/
theorem pow_selected_entry_zero {X : Matrix n n R}
    (D : IntegralRootStringAdjacentData X) (k : ℕ) (hk : 2 ≤ k) : (X ^ k) D.row D.col = 0 := by
  have h_col_row_zero : ∀ i, X i D.row = 0 := D.nextColumn
  have h_pow2_col_row : ∀ i, (X ^ 2) i D.row = 0 := by
    intro i
    simp [pow_two, Matrix.mul_apply, h_col_row_zero]
  have h_pow_ge2_col_row : ∀ m, 2 ≤ m → ∀ i, (X ^ m) i D.row = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h_pow2_col_row
    | succ m' hm' ih =>
      intro i
      rw [pow_succ]
      simp [Matrix.mul_apply, h_col_row_zero]
  have h_pow2_col_col : ∀ i, (X ^ 2) i D.col = 0 := by
    intro i
    simp [pow_two, Matrix.mul_apply, D.selectedColumn, h_col_row_zero]
  have h_pow_ge2_col_col : ∀ m, 2 ≤ m → ∀ i, (X ^ m) i D.col = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h_pow2_col_col
    | succ m' hm' ih =>
      intro i
      rw [pow_succ]
      simp [Matrix.mul_apply, D.selectedColumn, h_pow_ge2_col_row m' hm']
  exact h_pow_ge2_col_col k hk D.row

end IntegralRootStringAdjacentData

namespace RootCoordinateData

/-- **Construction of the primitive coordinate from an integral root-string
basis in AE.3.**  No `RootCoordinateData` or higher-power conclusion is a field
of the root-string input. -/
def of_rootStringBasis {p : ℕ} (X : Matrix n n R)
    (D : IntegralRootStringAdjacentData X) : RootCoordinateData X p where
  row := D.row
  col := D.col
  offDiagonal := D.offDiagonal
  rootEntry := D.selected_entry_isUnit
  higherPowersVanish k hk _ := D.pow_selected_entry_zero k hk

end RootCoordinateData
end VasiuICM

#print axioms VasiuICM.RootCoordinateData.of_rootStringBasis
