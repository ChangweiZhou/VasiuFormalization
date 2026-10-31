import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMap
import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitMap

/-! Literal projection of the actual integral–outgoing–integral–outgoing–integral word. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hue : IsUnit (e : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (a g c : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)

theorem awayIntegralOuterWeightedWord_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (awayIntegralLevelOriginalLimitMap p hp hp5 a ≫
      originalCyclicOutgoingLimitMap R e he hue ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalCyclicOutgoingLimitMap R d hd hud ≫ awayIntegralLevelOriginalLimitMap p hp hp5 c) ≫
        originalPrescribedDrinfeldLimitProjection R i =
    originalPrescribedDrinfeldLimitProjection R
      (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)) ≫
    awayIntegralLevelOriginalStageMap p hp hp5 a
      (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)) ≫
    originalCyclicRaisedStageMap R e he hue (originalThreeLevelDegreeRaise R d hd hud i) ≫
    awayIntegralLevelOriginalStageMap p hp hp5 g (originalThreeLevelDegreeRaise R d hd hud i) ≫
    originalCyclicRaisedStageMap R d hd hud i ≫ awayIntegralLevelOriginalStageMap p hp hp5 c i := by
  simp only [Category.assoc, originalCyclicOutgoingLimitMap_projection,
    originalCyclicOutgoingLimitMap_projection_assoc, originalCyclicOutgoingLimitLeg,
    awayIntegralLevelOriginalLimitMap_projection, awayIntegralLevelOriginalLimitMap_projection_assoc,
    awayIntegralLevelOriginalLimitLeg]

end VasiuICM
#print axioms VasiuICM.awayIntegralOuterWeightedWord_projection
