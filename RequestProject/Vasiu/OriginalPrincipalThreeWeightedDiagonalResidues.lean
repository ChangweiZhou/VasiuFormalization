import RequestProject.Vasiu.AwayIntegralWeightedDiagonalRelation
import RequestProject.Vasiu.WeightedDiagonalTwoInverseRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual ORIGINAL represented K3 points, with their produced integral lifts.
The hypothesis is solely the literal away-adic diagonal matrix equation. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime) (d : ℕ)
variable (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)

 theorem originalPrincipalThree_weightedDiagonal_residue
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    weightedDiagonalTwo d *
        (awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g')).val =
      (awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g)).val * weightedDiagonalTwo d :=
  awayIntegralMatrixResidue_weightedDiagonal p hp d _ _ n hn hnp h

 theorem originalPrincipalThree_weightedDiagonal_lowerLeft
    (hd : d ≠ 0) (hdp : Nat.Coprime d p)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    (awayIntegralMatrixResidue p hp d hd hdp
      (awayPrincipalThreeIntegralMatrixHom p hp g)).val 1 0 = 0 :=
  awayIntegralMatrixResidue_weightedDiagonal_lowerLeft p hp d _ _ hd hdp h

 theorem originalPrincipalThree_weightedDiagonal_inverse_residue
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    weightedDiagonalTwo d *
        ((awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g'))⁻¹).val =
      ((awayIntegralMatrixResidue p hp n hn hnp
          (awayPrincipalThreeIntegralMatrixHom p hp g))⁻¹).val * weightedDiagonalTwo d :=
  weightedDiagonalTwo_relation_inv d _ _
    (originalPrincipalThree_weightedDiagonal_residue p hp d g g' n hn hnp h)

end VasiuICM
#print axioms VasiuICM.originalPrincipalThree_weightedDiagonal_residue
#print axioms VasiuICM.originalPrincipalThree_weightedDiagonal_lowerLeft
#print axioms VasiuICM.originalPrincipalThree_weightedDiagonal_inverse_residue
