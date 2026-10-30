import RequestProject.Vasiu.AwayIntegralOriginalNormalizedResidue
import RequestProject.Vasiu.OriginalThreeScalarPaddedIndex
import RequestProject.Vasiu.OriginalScalarBalancedMiddleFiniteWord
import RequestProject.Vasiu.AwayIntegralDoubleWeightedNormalized
import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps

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
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
variable (hW : (b:RationalAwayFromPAdeleRing p hp) •
    (weightedDiagonalTwo e*(awayIntegralLevelMatrixHom p hp g⁻¹).val.val*weightedDiagonalTwo d) =
  (b':RationalAwayFromPAdeleRing p hp) •
    (weightedDiagonalTwo e'*(awayIntegralLevelMatrixHom p hp g'⁻¹).val.val*weightedDiagonalTwo d'))
local notation "C" => awayIntegralLevelOriginalIndexResidue p hp hp5 k g⁻¹
local notation "C2" => awayIntegralLevelOriginalIndexResidue p hp hp5 k2 g'⁻¹
local notation "F" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g⁻¹)
local notation "F2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g'⁻¹)

theorem awayIntegralScalarBalanced_normalized_reduction :
    (Units.val F).map (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) =
    Units.val (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N)))) C) :=
  awayIntegralOriginalIndexResidue_normalized_reduction p hp hp5 g⁻¹ k J
    ((originalThreeLevel_le_degreeRaise R e he hue k).trans hjJ)
    (e*(3*(d*N))*(b*b)) (3*(d*N)) hm hk
    (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b))

include he' hue' in
theorem awayIntegralScalarBalanced_normalized_otherReduction :
    (Units.val F2).map (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (ZMod (3*(d'*N)))) =
    Units.val (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk2)) (ZMod (3*(d'*N)))) C2) :=
  awayIntegralOriginalIndexResidue_normalized_reduction p hp hp5 g'⁻¹ k2 J
    ((originalThreeLevel_le_degreeRaise R e' he' hue' k2).trans hj2J)
    (e'*(3*(d'*N))*(b'*b')) (3*(d'*N)) hm2 hk2
    (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b'))

include hW in
theorem awayIntegralScalarBalanced_normalized_weighted :
    ((b:ZMod (e*(3*(d*N))*(b*b))) • (weightedDiagonalTwo e*Units.val F*weightedDiagonalTwo d)).map
      (ZMod.castHom (dvd_of_eq (Eq.symm (WeierstrassCubic.scalarPaddedMiddle_level_eq («N»:=N) h)))
        (ZMod (e'*(3*(d'*N))*(b'*b')))) =
    (b':ZMod (e'*(3*(d'*N))*(b'*b'))) • (weightedDiagonalTwo e'*Units.val F2*weightedDiagonalTwo d') :=
  scalarWeighted_relation_sameIndex hm hm2
    (WeierstrassCubic.scalarPaddedMiddle_level_eq («N»:=N) h) b e d b' e' d'
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J g⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 J g'⁻¹)
    (awayIntegralOriginalIndexResidue_inverse_scalarWeighted p hp b e d b' e' d' hp5 g g' J hW)

end VasiuICM
#print axioms VasiuICM.awayIntegralScalarBalanced_normalized_reduction
#print axioms VasiuICM.awayIntegralScalarBalanced_normalized_otherReduction
#print axioms VasiuICM.awayIntegralScalarBalanced_normalized_weighted
