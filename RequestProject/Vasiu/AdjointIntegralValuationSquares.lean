import RequestProject.Vasiu.GL2AdjointEntryFormulas
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Tactic.LinearCombination

/-! The four square entries of the actual adjoint representation control an
integral normalization at every prime, including two. No division by two is
used, and no preservation of a lattice is assumed. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
namespace VasiuICM.GL2Adjoint
variable {F : Type} [Field F]

private theorem square_valuation_bound (v : Valuation F ℤᵐ⁰) (x a d : F)
    (hx : v x ≤ 1) (h : x * d = a * a) : v a * v a ≤ v d := by
  calc
    v a * v a = v (a * a) := (map_mul v a a).symm
    _ = v (x * d) := congrArg v h.symm
    _ = v x * v d := map_mul v x d
    _ ≤ 1 * v d := mul_le_mul_right' hx _
    _ = v d := one_mul _

/-- All four entry squares are bounded by the determinant if the actual
adjoint matrix is integral. The selected entries contain no factor two. -/
theorem entry_square_valuation_le_det
    (v : Valuation F ℤᵐ⁰) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hAd : ∀ i j : Fin 3,
      v ((representation F g : Matrix (Fin 3) (Fin 3) F) i j) ≤ 1)
    (i j : Fin 2) :
    v (g i j) * v (g i j) ≤ v (Matrix.det (g : Matrix (Fin 2) (Fin 2) F)) := by
  fin_cases i <;> fin_cases j
  · apply square_valuation_bound v _ _ _ (hAd 1 1)
    have h := representation_mul_det g 1 1
    change (representation F g) 1 1 * Matrix.det (g : Matrix (Fin 2) (Fin 2) F) =
      g 0 0 * g 0 0 at h
    exact h
  · apply square_valuation_bound v (-((representation F g) 1 2)) _ _
      (by simpa only [v.map_neg] using! hAd 1 2)
    have h := representation_mul_det g 1 2
    change (representation F g) 1 2 * Matrix.det (g : Matrix (Fin 2) (Fin 2) F) =
      -(g 0 1 * g 0 1) at h
    rw [neg_mul, h, neg_neg]
    rfl
  · apply square_valuation_bound v (-((representation F g) 2 1)) _ _
      (by simpa only [v.map_neg] using! hAd 2 1)
    have h := representation_mul_det g 2 1
    change (representation F g) 2 1 * Matrix.det (g : Matrix (Fin 2) (Fin 2) F) =
      -(g 1 0 * g 1 0) at h
    rw [neg_mul, h, neg_neg]
    rfl
  · apply square_valuation_bound v _ _ _ (hAd 2 2)
    have h := representation_mul_det g 2 2
    change (representation F g) 2 2 * Matrix.det (g : Matrix (Fin 2) (Fin 2) F) =
      g 1 1 * g 1 1 at h
    exact h

/-- Once one maximal entry has been normalized to valuation one, integral
matrix entries and integral adjoint entries force a unit determinant. -/
theorem normalized_det_valuation_eq_one
    (v : Valuation F ℤᵐ⁰) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hg : ∀ i j : Fin 2, v (g i j) ≤ 1)
    (hAd : ∀ i j : Fin 3,
      v ((representation F g : Matrix (Fin 3) (Fin 3) F) i j) ≤ 1)
    (i j : Fin 2) (hij : v (g i j) = 1) :
    v (Matrix.det (g : Matrix (Fin 2) (Fin 2) F)) = 1 := by
  apply le_antisymm
  · rw [Matrix.det_fin_two]
    apply v.map_sub_le
    · rw [map_mul]
      exact (mul_le_mul' (hg 0 0) (hg 1 1)).trans_eq (one_mul 1)
    · rw [map_mul]
      exact (mul_le_mul' (hg 0 1) (hg 1 0)).trans_eq (one_mul 1)
  · have h := entry_square_valuation_le_det v g hAd i j
    simpa only [hij, one_mul] using! h

#print axioms entry_square_valuation_le_det
#print axioms normalized_det_valuation_eq_one
end VasiuICM.GL2Adjoint
