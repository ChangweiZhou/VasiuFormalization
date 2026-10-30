import RequestProject.Vasiu.ScalarWeightedDoubleMatrixRelation
import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues

noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime) (b e d b' e' d' : ℕ)
variable (g g' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))

theorem awayIntegralMatrixLift_scalarWeighted
    (h : (b:RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d) =
      (b':RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d')) :
    (b:RationalAwayFromPIntegralProduct p) • (weightedDiagonalTwo e * (awayIntegralMatrixLift p hp g).val * weightedDiagonalTwo d) =
      (b':RationalAwayFromPIntegralProduct p) • (weightedDiagonalTwo e' * (awayIntegralMatrixLift p hp g').val * weightedDiagonalTwo d') := by
  apply scalarWeightedDiagonalTwo_relation_of_map (integralRingHom (hell := hp))
    (integralRingHom_injective (hell := hp)) b e d b' e' d'
  have hg : (awayIntegralMatrixLift p hp g).val.map (integralRingHom (hell := hp)) = g.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g)
  have hg' : (awayIntegralMatrixLift p hp g').val.map (integralRingHom (hell := hp)) = g'.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g')
  rw [hg,hg']
  exact h

theorem awayIntegralMatrixResidue_scalarWeighted
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (h : (b:RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d) =
      (b':RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d')) :
    (b:ZMod n) • (weightedDiagonalTwo e * (awayIntegralMatrixResidue p hp n hn hnp g).val * weightedDiagonalTwo d) =
      (b':ZMod n) • (weightedDiagonalTwo e' * (awayIntegralMatrixResidue p hp n hn hnp g').val * weightedDiagonalTwo d') :=
  scalarWeightedDiagonalTwo_relation_map (rationalAwayIntegralResidue p hp n hn hnp)
    b e d b' e' d' (awayIntegralMatrixLift p hp g).val (awayIntegralMatrixLift p hp g').val
    (awayIntegralMatrixLift_scalarWeighted p hp b e d b' e' d' g g' h)

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem awayIntegralOriginalIndexResidue_inverse_scalarWeighted (hp5 : 5 ≤ p)
    (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (h : (b:RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d) =
      (b':RationalAwayFromPAdeleRing p hp) • (weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')) :
    (b:ZMod i.val.val) • (weightedDiagonalTwo e * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹).val * weightedDiagonalTwo d) =
      (b':ZMod i.val.val) • (weightedDiagonalTwo e' * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g'⁻¹).val * weightedDiagonalTwo d') :=
  awayIntegralMatrixResidue_scalarWeighted p hp b e d b' e' d'
    (awayIntegralLevelMatrixHom p hp g⁻¹) (awayIntegralLevelMatrixHom p hp g'⁻¹)
    i.val.val (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) h

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_scalarWeighted
#print axioms VasiuICM.awayIntegralMatrixResidue_scalarWeighted
#print axioms VasiuICM.awayIntegralOriginalIndexResidue_inverse_scalarWeighted
