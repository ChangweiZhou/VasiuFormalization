import RequestProject.Vasiu.OriginalPrincipalThreeWeightedDiagonalResidues
import RequestProject.Vasiu.DrinfeldWeightedMatrixSectionRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact adapter from original represented matrices to the native weighted
label convention used by the cyclic quotient. -/
noncomputable section
namespace VasiuICM

theorem degreeDiagonal_eq_weightedDiagonalTwo {n : ℕ} (d : ℕ) :
    DrinfeldMatrixIndex.degreeDiagonal (n := n) d = weightedDiagonalTwo d := by
  congr 1
  funext i
  fin_cases i <;> rfl

 theorem originalPrincipalThree_weightedLabel_relation
    (p : ℕ) (hp : p.Prime) (d : ℕ)
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    DrinfeldMatrixIndex.degreeDiagonal d *
        (awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g')).val =
      (awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g)).val *
        DrinfeldMatrixIndex.degreeDiagonal d := by
  simpa only [degreeDiagonal_eq_weightedDiagonalTwo] using!
    originalPrincipalThree_weightedDiagonal_residue p hp d g g' n hn hnp h

 theorem originalPrincipalThree_weightedLabel_inverse_relation
    (p : ℕ) (hp : p.Prime) (d : ℕ)
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    DrinfeldMatrixIndex.degreeDiagonal d *
        ((awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g'))⁻¹).val =
      ((awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g))⁻¹).val *
        DrinfeldMatrixIndex.degreeDiagonal d := by
  simpa only [degreeDiagonal_eq_weightedDiagonalTwo] using!
    originalPrincipalThree_weightedDiagonal_inverse_residue p hp d g g' n hn hnp h

end VasiuICM
#print axioms VasiuICM.degreeDiagonal_eq_weightedDiagonalTwo
#print axioms VasiuICM.originalPrincipalThree_weightedLabel_relation
#print axioms VasiuICM.originalPrincipalThree_weightedLabel_inverse_relation
