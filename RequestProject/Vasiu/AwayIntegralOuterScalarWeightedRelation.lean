import RequestProject.Vasiu.ScalarWeightedOuterMatrixRelation
import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues

/-! Ordered three-factor scalar-weighted relations descend
from rational away-from-p matrices to integral lifts and actual original
index residues. Inverses stay attached to their original ordered factors. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime) (b e d b' e' d' : ℕ)
variable (a g c a' g' c' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

theorem awayIntegralMatrixLift_outerScalarWeighted
    (h : (b:RationalAwayFromPAdeleRing p hp) • (a.val.val * weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d * c.val.val) =
      (b':RationalAwayFromPAdeleRing p hp) • (a'.val.val * weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d' * c'.val.val)) :
    (b:RationalAwayFromPIntegralProduct p) • ((awayIntegralMatrixLift p hp a).val * weightedDiagonalTwo e * (awayIntegralMatrixLift p hp g).val * weightedDiagonalTwo d * (awayIntegralMatrixLift p hp c).val) =
      (b':RationalAwayFromPIntegralProduct p) • ((awayIntegralMatrixLift p hp a').val * weightedDiagonalTwo e' * (awayIntegralMatrixLift p hp g').val * weightedDiagonalTwo d' * (awayIntegralMatrixLift p hp c').val) := by
  apply scalarWeightedOuterDiagonalTwo_relation_of_map (integralRingHom (hell := hp))
    (integralRingHom_injective (hell := hp)) b e d b' e' d'
  have hx0 : (awayIntegralMatrixLift p hp a).val.map (integralRingHom (hell := hp)) = a.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp a)
  have hx1 : (awayIntegralMatrixLift p hp g).val.map (integralRingHom (hell := hp)) = g.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g)
  have hx2 : (awayIntegralMatrixLift p hp c).val.map (integralRingHom (hell := hp)) = c.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp c)
  have hx3 : (awayIntegralMatrixLift p hp a').val.map (integralRingHom (hell := hp)) = a'.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp a')
  have hx4 : (awayIntegralMatrixLift p hp g').val.map (integralRingHom (hell := hp)) = g'.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp g')
  have hx5 : (awayIntegralMatrixLift p hp c').val.map (integralRingHom (hell := hp)) = c'.val.val :=
    congrArg Units.val (awayIntegralMatrixLift_spec p hp c')
  rw [hx0,hx1,hx2,hx3,hx4,hx5]
  exact h

theorem awayIntegralMatrixResidue_outerScalarWeighted
    (n : ℕ) (hn : n≠0) (hnp : Nat.Coprime n p)
    (h : (b:RationalAwayFromPAdeleRing p hp) • (a.val.val * weightedDiagonalTwo e * g.val.val * weightedDiagonalTwo d * c.val.val) =
      (b':RationalAwayFromPAdeleRing p hp) • (a'.val.val * weightedDiagonalTwo e' * g'.val.val * weightedDiagonalTwo d' * c'.val.val)) :
    (b:ZMod n) • ((awayIntegralMatrixResidue p hp n hn hnp a).val * weightedDiagonalTwo e * (awayIntegralMatrixResidue p hp n hn hnp g).val * weightedDiagonalTwo d * (awayIntegralMatrixResidue p hp n hn hnp c).val) =
      (b':ZMod n) • ((awayIntegralMatrixResidue p hp n hn hnp a').val * weightedDiagonalTwo e' * (awayIntegralMatrixResidue p hp n hn hnp g').val * weightedDiagonalTwo d' * (awayIntegralMatrixResidue p hp n hn hnp c').val) :=
  scalarWeightedOuterDiagonalTwo_relation_map (rationalAwayIntegralResidue p hp n hn hnp)
    b e d b' e' d'
    (awayIntegralMatrixLift p hp a).val (awayIntegralMatrixLift p hp g).val (awayIntegralMatrixLift p hp c).val (awayIntegralMatrixLift p hp a').val (awayIntegralMatrixLift p hp g').val (awayIntegralMatrixLift p hp c').val
    (awayIntegralMatrixLift_outerScalarWeighted p hp b e d b' e' d' a g c a' g' c' h)

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem awayIntegralOriginalIndexResidue_inverse_outerScalarWeighted (hp5 : 5≤p)
    (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (h : (b:RationalAwayFromPAdeleRing p hp) • ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
      (b':RationalAwayFromPAdeleRing p hp) • ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' * (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val)) :
    (b:ZMod i.val.val) • ((awayIntegralLevelOriginalIndexResidue p hp hp5 i a⁻¹).val * weightedDiagonalTwo e * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹).val * weightedDiagonalTwo d * (awayIntegralLevelOriginalIndexResidue p hp hp5 i c⁻¹).val) =
      (b':ZMod i.val.val) • ((awayIntegralLevelOriginalIndexResidue p hp hp5 i a'⁻¹).val * weightedDiagonalTwo e' * (awayIntegralLevelOriginalIndexResidue p hp hp5 i g'⁻¹).val * weightedDiagonalTwo d' * (awayIntegralLevelOriginalIndexResidue p hp hp5 i c'⁻¹).val) :=
  awayIntegralMatrixResidue_outerScalarWeighted p hp b e d b' e' d'
    (awayIntegralLevelMatrixHom p hp a⁻¹) (awayIntegralLevelMatrixHom p hp g⁻¹) (awayIntegralLevelMatrixHom p hp c⁻¹) (awayIntegralLevelMatrixHom p hp a'⁻¹) (awayIntegralLevelMatrixHom p hp g'⁻¹) (awayIntegralLevelMatrixHom p hp c'⁻¹)
    i.val.val (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) h

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_outerScalarWeighted
#print axioms VasiuICM.awayIntegralMatrixResidue_outerScalarWeighted
#print axioms VasiuICM.awayIntegralOriginalIndexResidue_inverse_outerScalarWeighted
