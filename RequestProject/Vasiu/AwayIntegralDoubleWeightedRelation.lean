import RequestProject.Vasiu.DoubleWeightedMatrixRelation
import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues

/-! Actual integral lifts and original-index inverse residues preserve a
literal two-sided weighted ambient relation. There is no denominator
cancellation or assumed residue relation. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime) (e d e' d' : ℕ)
variable (g g' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))

theorem awayIntegralMatrixLift_doubleWeighted
    (h : weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d') :
    weightedDiagonalTwo e * (awayIntegralMatrixLift p hp g).val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * (awayIntegralMatrixLift p hp g').val * weightedDiagonalTwo d' := by
  apply weightedDiagonalTwo_double_relation_of_map (integralRingHom (hell := hp))
    (integralRingHom_injective (hell := hp)) e d e' d'
  have hg : (awayIntegralMatrixLift p hp g).val.map (integralRingHom (hell := hp)) = g.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g)
  have hg' : (awayIntegralMatrixLift p hp g').val.map (integralRingHom (hell := hp)) = g'.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g')
  rw [hg,hg']
  exact h

theorem awayIntegralMatrixResidue_doubleWeighted
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d') :
    weightedDiagonalTwo e * (awayIntegralMatrixResidue p hp n hn hnp g).val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * (awayIntegralMatrixResidue p hp n hn hnp g').val * weightedDiagonalTwo d' :=
  weightedDiagonalTwo_double_relation_map (rationalAwayIntegralResidue p hp n hn hnp)
    e d e' d' (awayIntegralMatrixLift p hp g).val (awayIntegralMatrixLift p hp g').val
    (awayIntegralMatrixLift_doubleWeighted p hp e d e' d' g g' h)

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem awayIntegralOriginalIndexResidue_inverse_doubleWeighted (hp5 : 5 ≤ p)
    (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (h : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d') :
    weightedDiagonalTwo e * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹).val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g'⁻¹).val * weightedDiagonalTwo d' :=
  awayIntegralMatrixResidue_doubleWeighted p hp e d e' d'
    (awayIntegralLevelMatrixHom p hp g⁻¹) (awayIntegralLevelMatrixHom p hp g'⁻¹)
    i.val.val (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) h

theorem awayIntegralOriginalIndexResidue_inverse_doubleWeighted_reduce (hp5 : 5 ≤ p)
    (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hij : i ≤ j)
    (h : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d') :
    (weightedDiagonalTwo e * (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹).val *
      weightedDiagonalTwo d).map (ZMod.castHom hij (ZMod i.val.val)) =
      weightedDiagonalTwo e' * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g'⁻¹).val *
        weightedDiagonalTwo d' := by
  rw [weightedDiagonalTwo_double_map]
  have hr : (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹).val.map
      (ZMod.castHom hij (ZMod i.val.val)) =
        (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹).val :=
    congrArg Units.val (awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g⁻¹ hij)
  rw [hr]
  exact awayIntegralOriginalIndexResidue_inverse_doubleWeighted p hp e d e' d' hp5 g g' i h

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_doubleWeighted
#print axioms VasiuICM.awayIntegralMatrixResidue_doubleWeighted
#print axioms VasiuICM.awayIntegralOriginalIndexResidue_inverse_doubleWeighted

#print axioms VasiuICM.awayIntegralOriginalIndexResidue_inverse_doubleWeighted_reduce
