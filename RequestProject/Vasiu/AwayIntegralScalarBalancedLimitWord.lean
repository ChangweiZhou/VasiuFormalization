import RequestProject.Vasiu.AwayIntegralScalarBalancedFiniteWord
import RequestProject.Vasiu.AwayIntegralDoubleWeightedLimitProjection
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
variable (hue : IsUnit (e:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud : IsUnit (d:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hub : IsUnit (b:CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hue' : IsUnit (e':CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud' : IsUnit (d':CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (i : ThreeDivisibleUnitDrinfeldLevel (ReflexPrimeDatum.localRing (basePrime p hp)))
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "N" => i.val.val/3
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

include h hb hb' hub hW

theorem awayIntegralScalarBalanced_stageWord_eq :
    originalPrescribedDrinfeldTransitionMap R hjJ (Subtype.property j) Dj HJ ≫
      ((originalCyclicRaisedStageMap R e he hue k ≫ awayIntegralLevelOriginalStageMap p hp hp5 g k) ≫
        originalCyclicRaisedStageMap R d hd hud i) =
    originalPrescribedDrinfeldTransitionMap R hj2J (Subtype.property j2) Dj2 HJ ≫
      ((originalCyclicRaisedStageMap R e' he' hue' k2 ≫ awayIntegralLevelOriginalStageMap p hp hp5 g' k2) ≫
        originalCyclicRaisedStageMap R d' hd' hud' i) := by
  letI : NeZero e := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero e' := ⟨by omega⟩
  letI : NeZero d' := ⟨by omega⟩
  letI : NeZero b' := ⟨by omega⟩
  letI := originalThreeLevel_div_three_neZero R i
  have hf := awayIntegralScalarBalanced_finiteWord_eq p hp hp5 e d b e' d' b'
    he hd hb he' hd' hb' hue hud hub hue' hud' i h g g' hW
  simpa only [originalCyclicRaisedStageMap,originalThreeLevelDegreeRaise_div_three,
    awayIntegralLevelOriginalStageMap,Category.assoc] using hf

theorem awayIntegralScalarBalanced_projectedWord_eq :
    originalPrescribedDrinfeldLimitProjection R j ≫
      (originalCyclicRaisedStageMap R e he hue k ≫ awayIntegralLevelOriginalStageMap p hp hp5 g k) ≫
        originalCyclicRaisedStageMap R d hd hud i =
    originalPrescribedDrinfeldLimitProjection R j2 ≫
      (originalCyclicRaisedStageMap R e' he' hue' k2 ≫ awayIntegralLevelOriginalStageMap p hp hp5 g' k2) ≫
        originalCyclicRaisedStageMap R d' hd' hud' i := by
  have hf := congrArg (fun f => originalPrescribedDrinfeldLimitProjection R J ≫ f)
    (awayIntegralScalarBalanced_stageWord_eq p hp hp5 e d b e' d' b'
      he hd hb he' hd' hb' hue hud hub hue' hud' i h g g' hW)
  simp only [← Category.assoc] at hf ⊢
  rw [originalPrescribedDrinfeldLimitProjection_compat R hjJ,
    originalPrescribedDrinfeldLimitProjection_compat R hj2J] at hf
  exact hf

theorem awayIntegralScalarBalanced_limitWord_eq :
    (originalCyclicOutgoingLimitMap R e he hue ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g) ≫
      originalCyclicOutgoingLimitMap R d hd hud =
    (originalCyclicOutgoingLimitMap R e' he' hue' ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g') ≫
      originalCyclicOutgoingLimitMap R d' hd' hud' := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro idx
  change _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop =
    _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop
  rw [awayIntegralDoubleWeightedWord_projection,awayIntegralDoubleWeightedWord_projection]
  exact awayIntegralScalarBalanced_projectedWord_eq p hp hp5 e d b e' d' b'
    he hd hb he' hd' hb' hue hud hub hue' hud' idx.unop h g g' hW

end VasiuICM
#print axioms VasiuICM.awayIntegralScalarBalanced_stageWord_eq
#print axioms VasiuICM.awayIntegralScalarBalanced_projectedWord_eq
#print axioms VasiuICM.awayIntegralScalarBalanced_limitWord_eq
