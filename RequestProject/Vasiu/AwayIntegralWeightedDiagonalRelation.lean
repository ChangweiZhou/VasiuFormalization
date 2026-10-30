import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation
import RequestProject.Vasiu.AwayPrincipalThreeResidueHom

/-! The original represented integral matrices retain their weighted diagonal
relation in the integral product and every actual finite residue. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)
variable (d : ℕ)
variable (g g' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))

private theorem awayIntegralMatrixLift_val_map
    (a : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    (awayIntegralMatrixLift p hp a).val.map (integralRingHom (hell := hp)) = a.val.val :=
  congrArg Units.val (awayIntegralMatrixLift_spec p hp a)

 theorem awayIntegralMatrixLift_weightedDiagonal
    (h : weightedDiagonalTwo d * g'.val.val = g.val.val * weightedDiagonalTwo d) :
    weightedDiagonalTwo d * (awayIntegralMatrixLift p hp g').val =
      (awayIntegralMatrixLift p hp g).val * weightedDiagonalTwo d := by
  apply weightedDiagonalTwo_relation_of_map (integralRingHom (hell := hp))
    (integralRingHom_injective (hell := hp)) d
  rw [awayIntegralMatrixLift_val_map, awayIntegralMatrixLift_val_map]
  exact h

 theorem awayIntegralMatrixResidue_weightedDiagonal
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo d * g'.val.val = g.val.val * weightedDiagonalTwo d) :
    weightedDiagonalTwo d * (awayIntegralMatrixResidue p hp n hn hnp g').val =
      (awayIntegralMatrixResidue p hp n hn hnp g).val * weightedDiagonalTwo d :=
  weightedDiagonalTwo_relation_map (rationalAwayIntegralResidue p hp n hn hnp) d
    (awayIntegralMatrixLift p hp g).val (awayIntegralMatrixLift p hp g').val
    (awayIntegralMatrixLift_weightedDiagonal p hp d g g' h)

 theorem awayIntegralMatrixResidue_weightedDiagonal_lowerLeft
    (hd : d ≠ 0) (hdp : Nat.Coprime d p)
    (h : weightedDiagonalTwo d * g'.val.val = g.val.val * weightedDiagonalTwo d) :
    (awayIntegralMatrixResidue p hp d hd hdp g).val 1 0 = 0 :=
  weightedDiagonalTwo_relation_residue_lowerLeft d
    (rationalAwayIntegralResidue p hp d hd hdp)
    (awayIntegralMatrixLift p hp g).val (awayIntegralMatrixLift p hp g').val
    (awayIntegralMatrixLift_weightedDiagonal p hp d g g' h)

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_weightedDiagonal
#print axioms VasiuICM.awayIntegralMatrixResidue_weightedDiagonal
#print axioms VasiuICM.awayIntegralMatrixResidue_weightedDiagonal_lowerLeft
