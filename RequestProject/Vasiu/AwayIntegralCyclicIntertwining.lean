import RequestProject.Vasiu.AwayIntegralDoubleWeightedLimitWord
import RequestProject.Vasiu.WeightedDiagonalTwoInverseRelation
import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMultiplication
import RequestProject.Vasiu.OriginalCyclicOutgoingLimitIso

/-! Whole represented-integral intertwining, without a principal-three
restriction or an assertion that the diagonal normalizes the integral group. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (h : weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp g').val.val =
  (awayIntegralLevelMatrixHom p hp g).val.val * weightedDiagonalTwo d)
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)

include h in
theorem awayIntegralCyclic_intertwining :
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫ originalCyclicOutgoingLimitMap R d hd hu =
    originalCyclicOutgoingLimitMap R d hd hu ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g' := by
  have hinv := weightedDiagonalTwo_relation_inv d
    (awayIntegralLevelMatrixHom p hp g).val (awayIntegralLevelMatrixHom p hp g').val h
  have hi : weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val =
      (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d := by
    simpa only [map_inv] using! hinv
  have hsquare : (weightedDiagonalTwo (d*d) : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) =
      weightedDiagonalTwo d * weightedDiagonalTwo d := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal, Nat.cast_mul]
  have hpadMatrix :
      weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo (d*d) =
      weightedDiagonalTwo (d*d) * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d := by
    calc
      _ = weightedDiagonalTwo d * ((awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d) * weightedDiagonalTwo d := by
        rw [hsquare]; simp only [mul_assoc]
      _ = weightedDiagonalTwo d * (weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val) * weightedDiagonalTwo d := by rw [← hi]
      _ = _ := by rw [hsquare]; simp only [mul_assoc]
  have hpad := awayIntegralDoubleWeighted_limitWord_eq p hp hp5 d (d*d) (d*d) d
    hd (originalDegreeProduct_two_le d d hd hd) (originalDegreeProduct_two_le d d hd hd) hd
    hu (originalDegreeProduct_isUnit R d d hu hu) (originalDegreeProduct_isUnit R d d hu hu) hu
    (by ring) g g' hpadMatrix
  rw [← originalCyclicOutgoingLimitMap_mul R d d hd hd hu hu] at hpad
  let T := originalCyclicOutgoingLimitMap R d hd hu
  letI : IsIso T := by
    change IsIso (originalCyclicOutgoingLimitIso R d hd hu).hom
    infer_instance
  apply (cancel_epi T).1
  apply (cancel_mono T).1
  simpa only [T, Category.assoc] using! hpad

end VasiuICM
#print axioms VasiuICM.awayIntegralCyclic_intertwining
