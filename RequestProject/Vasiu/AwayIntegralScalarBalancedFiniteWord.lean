import RequestProject.Vasiu.AwayIntegralScalarBalancedNormalized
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

include hb' hW in
theorem awayIntegralScalarBalanced_finiteWord_eq :
    (originalPrescribedDrinfeldTransitionMap R hjJ (Subtype.property j) Dj HJ ≫
      (originalCyclicOutgoingMap R Dj e (d*N) he hj Ek hk ≫ originalStageMatrixMap R Ek (Subtype.property k) C)) ≫
        originalCyclicOutgoingMap R Ek d N hd (Eq.trans hk (Nat.mul_left_comm 3 d N)) Ti hi =
    (originalPrescribedDrinfeldTransitionMap R hj2J (Subtype.property j2) Dj2 HJ ≫
      (originalCyclicOutgoingMap R Dj2 e' (d'*N) he' hj2 Ek2 hk2 ≫ originalStageMatrixMap R Ek2 (Subtype.property k2) C2)) ≫
        originalCyclicOutgoingMap R Ek2 d' N hd' (Eq.trans hk2 (Nat.mul_left_comm 3 d' N)) Ti hi := by
  have hred := awayIntegralScalarBalanced_normalized_reduction p hp hp5 e d b he hd hb hue hud hub i g
  have hred2 := awayIntegralScalarBalanced_normalized_otherReduction p hp hp5 e d b e' d' b' he hd hb he' hd' hue hud hub hue' hud' i h g'
  have hweight := awayIntegralScalarBalanced_normalized_weighted p hp hp5 e d b e' d' b' he hd hb hue hud hub i h g g' hW
  exact originalScalarBalancedMiddle_finiteWord_eq R Dj Dj2 HJ Ek Ek2 e d b e' d' b' N
    he hd hb he' hd' hb' hj hj2 hJ h hk hk2 (Subtype.property k) (Subtype.property k2)
    C C2 F F2 hred hred2 hweight Ti hi

end VasiuICM
#print axioms VasiuICM.awayIntegralScalarBalanced_finiteWord_eq
