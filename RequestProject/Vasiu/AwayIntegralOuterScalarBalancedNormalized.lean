import RequestProject.Vasiu.AwayIntegralOuterScalarWeightedRelation
import RequestProject.Vasiu.AwayIntegralScalarBalancedNormalized

/-! Ordered full outer residues at the SAME actual original
scalar-padded index, normalized to each balanced numerical modulus. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

/-- Normalize only the upper modulus; retain the actual original target level. -/
theorem awayIntegralOriginalIndexResidue_normalized_toActual
    (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (g : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
    (i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hij : i≤j) (m : ℕ) (hm : j.val.val=m) (hnm : i.val.val∣m) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod i.val.val))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod m))
        (awayIntegralLevelOriginalIndexResidue p hp hp5 j g)) =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i g := by
  have hnj : i.val.val∣j.val.val := hnm.trans (dvd_of_eq hm.symm)
  rw [generalLinearResidueMap_comp hnm (dvd_of_eq hm.symm) hnj]
  exact awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g hij

end VasiuICM

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
variable (e d b e' d' b' : ℕ) (he : 2≤e) (hd : 2≤d) (hb : 2≤b)
variable (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b']
variable (hue : IsUnit (e:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud : IsUnit (d:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hub : IsUnit (b:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hue' : IsUnit (e':CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud' : IsUnit (d':CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (i : ThreeDivisibleUnitDrinfeldLevel (ReflexPrimeDatum.localRing (basePrime p hp)))
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "N" => i.val.val/3
variable [NeZero (i.val.val/3)]
local notation "k" => originalThreeLevelDegreeRaise R d hd hud i
local notation "k2" => originalThreeLevelDegreeRaise R d' hd' hud' i
local notation "j" => originalThreeLevelDegreeRaise R e he hue k
local notation "j2" => originalThreeLevelDegreeRaise R e' he' hue' k2
local notation "J" => originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i
local notation "hj" => originalThreeDoubleDegreeRaise_normalized p hp e d he hd hue hud i
local notation "hj2" => originalThreeDoubleDegreeRaise_normalized p hp e' d' he' hd' hue' hud' i
local notation "hk" => originalThreeLevelDegreeRaise_middleIndex R d hd hud i
local notation "hk2" => originalThreeLevelDegreeRaise_middleIndex R d' hd' hud' i
local notation "hi" => originalThreeLevel_eq_three_mul_div R i
local notation "hJ" => originalThreeScalarPaddedIndex_level R e d b he hd hb hue hud hub i
local notation "hm" => originalThreeScalarPaddedIndex_normalized R e d b he hd hb hue hud hub i
local notation "hm2" => originalThreeScalarPaddedIndex_other_normalized R e d b he hd hb hue hud hub i e' d' b' h
local notation "hjJ" => originalThreeScalarPaddedIndex_over R e d b he hd hb hue hud hub i
local notation "hj2J" => originalThreeScalarPaddedIndex_over_other R e d b he hd hb hue hud hub i e' d' b' he' hd' hue' hud' h
local notation "Dj" => originalPrescribedDrinfeldAlgebra R (Subtype.val j) (Subtype.property j)
local notation "Dj2" => originalPrescribedDrinfeldAlgebra R (Subtype.val j2) (Subtype.property j2)
local notation "HJ" => originalPrescribedDrinfeldAlgebra R (Subtype.val J) (Subtype.property J)
local notation "Ek" => originalPrescribedDrinfeldAlgebra R (Subtype.val k) (Subtype.property k)
local notation "Ek2" => originalPrescribedDrinfeldAlgebra R (Subtype.val k2) (Subtype.property k2)
local notation "Ti" => originalPrescribedDrinfeldAlgebra R i.val i.property
variable (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
variable (hW : (b:RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
      (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
      (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
  (b':RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' *
      (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' *
      (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val))
local notation "P" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J a⁻¹)
local notation "F" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g⁻¹)
local notation "Q" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J c⁻¹)
local notation "P2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J a'⁻¹)
local notation "F2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g'⁻¹)
local notation "Q2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J c'⁻¹)

include hW in
 theorem awayIntegralOuterScalarBalanced_normalized_weighted :
    ((b:ZMod (e*(3*(d*N))*(b*b))) •
      (Units.val P * weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d * Units.val Q)).map
      (ZMod.castHom (dvd_of_eq (Eq.symm (WeierstrassCubic.scalarPaddedMiddle_level_eq («N»:=N) h)))
        (ZMod (e'*(3*(d'*N))*(b'*b')))) =
    (b':ZMod (e'*(3*(d'*N))*(b'*b'))) •
      (Units.val P2 * weightedDiagonalTwo e' * Units.val F2 * weightedDiagonalTwo d' * Units.val Q2) :=
  scalarWeightedOuter_relation_sameIndex hm hm2
    (WeierstrassCubic.scalarPaddedMiddle_level_eq («N»:=N) h) b e d b' e' d'
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J a⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J g⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J c⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J a'⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J g'⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J c'⁻¹)
    (awayIntegralOriginalIndexResidue_inverse_outerScalarWeighted p hp b e d b' e' d' hp5 a g c a' g' c' J hW)

local notation "hiJ" => le_trans (originalThreeLevel_le_degreeRaise R d hd hud i)
  (le_trans (originalThreeLevel_le_degreeRaise R e he hue k) hjJ)
local notation "hiM" => dvd_trans hiJ (dvd_of_eq hm)
local notation "hiM2" => dvd_trans hiJ (dvd_of_eq hm2)

theorem awayIntegralOuterScalarBalanced_normalized_targetReduction :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hiM (ZMod i.val.val)) Q =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i c⁻¹ :=
  awayIntegralOriginalIndexResidue_normalized_toActual p hp hp5 c⁻¹ i J hiJ
    (e*(3*(d*N))*(b*b)) hm hiM

theorem awayIntegralOuterScalarBalanced_normalized_otherTargetReduction :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hiM2 (ZMod i.val.val)) Q2 =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i c'⁻¹ :=
  awayIntegralOriginalIndexResidue_normalized_toActual p hp hp5 c'⁻¹ i J hiJ
    (e'*(3*(d'*N))*(b'*b')) hm2 hiM2

end VasiuICM
#print axioms VasiuICM.awayIntegralOriginalIndexResidue_normalized_toActual
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_normalized_weighted
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_normalized_targetReduction
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_normalized_otherTargetReduction
