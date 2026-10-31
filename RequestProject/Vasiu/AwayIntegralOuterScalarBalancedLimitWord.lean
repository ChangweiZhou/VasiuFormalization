import RequestProject.Vasiu.AwayIntegralOuterScalarBalancedFiniteWord
import RequestProject.Vasiu.AwayIntegralOuterWeightedLimitProjection

/-! Equality of the actual integral–outgoing–integral–
outgoing–integral limit words, derived from the unchanged original finite
diagram and its jointly determining projections. -/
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
variable (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
variable (hW : (b:RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
      (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
      (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
  (b':RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' *
      (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' *
      (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val))

include h hb hb' hub hW

theorem awayIntegralOuterScalarBalanced_stageWord_eq :
    originalPrescribedDrinfeldTransitionMap R hjJ (Subtype.property j) Dj HJ ≫
      awayIntegralLevelOriginalStageMap p hp hp5 a j ≫
      originalCyclicRaisedStageMap R e he hue k ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g k ≫
      originalCyclicRaisedStageMap R d hd hud i ≫
      awayIntegralLevelOriginalStageMap p hp hp5 c i =
    originalPrescribedDrinfeldTransitionMap R hj2J (Subtype.property j2) Dj2 HJ ≫
      awayIntegralLevelOriginalStageMap p hp hp5 a' j2 ≫
      originalCyclicRaisedStageMap R e' he' hue' k2 ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g' k2 ≫
      originalCyclicRaisedStageMap R d' hd' hud' i ≫
      awayIntegralLevelOriginalStageMap p hp hp5 c' i := by
  letI : NeZero e := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero e' := ⟨by omega⟩
  letI : NeZero d' := ⟨by omega⟩
  letI : NeZero b' := ⟨by omega⟩
  letI := originalThreeLevel_div_three_neZero R i
  have hf := awayIntegralOuterScalarBalanced_finiteWord_eq p hp hp5 e d b e' d' b'
    he hd hb he' hd' hb' hue hud hub hue' hud' i h a g c a' g' c' hW
  -- Expand only the actual algebra composition, choosing its lower-stage
  -- transition-then-matrix presentation; no geometric classifier is unfolded.
  simpa only [originalScalarPaddedMatrixPrefixMiddleAlgebra,
    originalClassifierPointMiddleAlgebra, originalScalarPaddedMatrixPrefixAlgebra,
    OriginalMarkedFamily.nativeAlgHomSpec_comp, originalCyclicOutgoingAlgebra_spec,
    originalCyclicOutgoingMatrixAlgebra_spec, originalCyclicOutgoingGroundTransition_spec,
    originalStageMatrixAlgebra_spec, originalCyclicRaisedStageMap,
    originalThreeLevelDegreeRaise_div_three, awayIntegralLevelOriginalStageMap,
    Category.assoc] using hf

theorem awayIntegralOuterScalarBalanced_projectedWord_eq :
    originalPrescribedDrinfeldLimitProjection R j ≫
      awayIntegralLevelOriginalStageMap p hp hp5 a j ≫
      originalCyclicRaisedStageMap R e he hue k ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g k ≫
      originalCyclicRaisedStageMap R d hd hud i ≫
      awayIntegralLevelOriginalStageMap p hp hp5 c i =
    originalPrescribedDrinfeldLimitProjection R j2 ≫
      awayIntegralLevelOriginalStageMap p hp hp5 a' j2 ≫
      originalCyclicRaisedStageMap R e' he' hue' k2 ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g' k2 ≫
      originalCyclicRaisedStageMap R d' hd' hud' i ≫
      awayIntegralLevelOriginalStageMap p hp hp5 c' i := by
  have hf := congrArg (fun f => originalPrescribedDrinfeldLimitProjection R J ≫ f)
    (awayIntegralOuterScalarBalanced_stageWord_eq p hp hp5 e d b e' d' b'
      he hd hb he' hd' hb' hue hud hub hue' hud' i h a g c a' g' c' hW)
  simp only [← Category.assoc] at hf ⊢
  rw [originalPrescribedDrinfeldLimitProjection_compat R hjJ,
    originalPrescribedDrinfeldLimitProjection_compat R hj2J] at hf
  exact hf

theorem awayIntegralOuterScalarBalanced_limitWord_eq :
    (awayIntegralLevelOriginalLimitMap p hp hp5 a ≫
      originalCyclicOutgoingLimitMap R e he hue ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalCyclicOutgoingLimitMap R d hd hud ≫ awayIntegralLevelOriginalLimitMap p hp hp5 c) =
    (awayIntegralLevelOriginalLimitMap p hp hp5 a' ≫
      originalCyclicOutgoingLimitMap R e' he' hue' ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g' ≫
      originalCyclicOutgoingLimitMap R d' hd' hud' ≫ awayIntegralLevelOriginalLimitMap p hp hp5 c') := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro idx
  change _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop =
    _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop
  rw [awayIntegralOuterWeightedWord_projection, awayIntegralOuterWeightedWord_projection]
  exact awayIntegralOuterScalarBalanced_projectedWord_eq p hp hp5 e d b e' d' b'
    he hd hb he' hd' hb' hue hud hub hue' hud' idx.unop h a g c a' g' c' hW

end VasiuICM
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_stageWord_eq
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_projectedWord_eq
#print axioms VasiuICM.awayIntegralOuterScalarBalanced_limitWord_eq
