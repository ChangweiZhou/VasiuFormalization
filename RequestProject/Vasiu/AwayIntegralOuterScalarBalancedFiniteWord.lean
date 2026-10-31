import RequestProject.Vasiu.AwayIntegralOuterScalarBalancedNormalized
import RequestProject.Vasiu.OriginalScalarBalancedOuterFiniteWord
import RequestProject.Vasiu.AwayIntegralScalarBalancedFiniteWord

/-! The rational ordered three-factor weighted relation
identifies actual original outer finite words. All source, middle and target
residue compatibilities are produced on the original index diagram. -/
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
local instance outerScalarBalancedFiniteGroundJ : Algebra R (OriginalPrescribedDrinfeldAlgebra.carrier HJ) := outgoingSourceGroundAlgebra R HJ
local instance outerScalarBalancedFiniteGroundI : Algebra R (OriginalPrescribedDrinfeldAlgebra.carrier Ti) := outgoingSourceGroundAlgebra R Ti
variable (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
variable (hW : (b:RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
      (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
      (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
  (b':RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' *
      (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' *
      (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val))
local notation "P" => awayIntegralLevelOriginalIndexResidue p hp hp5 j a⁻¹
local notation "P2" => awayIntegralLevelOriginalIndexResidue p hp hp5 j2 a'⁻¹
local notation "PJ" => awayIntegralLevelOriginalIndexResidue p hp hp5 J a⁻¹
local notation "PJ2" => awayIntegralLevelOriginalIndexResidue p hp hp5 J a'⁻¹
local notation "C" => awayIntegralLevelOriginalIndexResidue p hp hp5 k g⁻¹
local notation "C2" => awayIntegralLevelOriginalIndexResidue p hp hp5 k2 g'⁻¹
local notation "Qi" => awayIntegralLevelOriginalIndexResidue p hp hp5 i c⁻¹
local notation "Qi2" => awayIntegralLevelOriginalIndexResidue p hp hp5 i c'⁻¹
local notation "F" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g⁻¹)
local notation "F2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J g'⁻¹)
local notation "Qfull" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm)) (ZMod (e*(3*(d*N))*(b*b))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J c⁻¹)
local notation "Qfull2" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_of_eq (Eq.symm hm2)) (ZMod (e'*(3*(d'*N))*(b'*b'))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 J c'⁻¹)
local notation "gamma" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hjJ (Subtype.property j) Dj HJ Ek Ti P
  e d N he hd hj hk hi (Subtype.property k) C
local notation "gamma2" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hj2J (Subtype.property j2) Dj2 HJ Ek2 Ti P2
  e' d' N he' hd' hj2 hk2 hi (Subtype.property k2) C2

include hb' h he' hd' hue' hud' hW in
 theorem awayIntegralOuterScalarBalanced_finiteWord_eq :
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫
      originalStageMatrixMap R Ti (Subtype.property i) Qi) =
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma2)) ≫
      originalStageMatrixMap R Ti (Subtype.property i) Qi2) := by
  have hP := awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 a⁻¹ hjJ
  have hP2 := awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 a'⁻¹ hj2J
  have hred := awayIntegralScalarBalanced_normalized_reduction p hp hp5 e d b he hd hb hue hud hub i g
  have hred2 := awayIntegralScalarBalanced_normalized_otherReduction p hp hp5 e d b e' d' b' he hd hb he' hd' hue hud hub hue' hud' i h g'
  have hQ := awayIntegralOuterScalarBalanced_normalized_targetReduction p hp hp5 e d b he hd hb hue hud hub i c
  have hQ2 := awayIntegralOuterScalarBalanced_normalized_otherTargetReduction p hp hp5 e d b e' d' b' he hd hb hue hud hub i h c'
  have hweight := awayIntegralOuterScalarBalanced_normalized_weighted p hp hp5 e d b e' d' b' he hd hb hue hud hub i h a g c a' g' c' hW
  exact originalScalarBalancedOuter_finiteWord_eq R Dj Dj2 HJ Ek Ek2 Ti
    e d b e' d' b' N he hd hb he' hd' hb' hj hj2 hJ h hk hk2 hi
    (Subtype.property k) (Subtype.property k2) (Subtype.property i)
    P P2 PJ PJ2 hP hP2 C C2 F F2 hred hred2 Qi Qi2 Qfull Qfull2 hQ hQ2 hweight

end VasiuICM
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_finiteWord_eq
