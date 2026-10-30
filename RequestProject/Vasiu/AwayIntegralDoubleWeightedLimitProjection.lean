import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMap
import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitMap

/-! Literal projection of the actual outgoing–integral–outgoing word. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hue : IsUnit (e : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)

theorem awayIntegralDoubleWeightedWord_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ((originalCyclicOutgoingLimitMap R e he hue ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g) ≫
      originalCyclicOutgoingLimitMap R d hd hud) ≫ originalPrescribedDrinfeldLimitProjection R i =
    originalPrescribedDrinfeldLimitProjection R
      (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)) ≫
    (originalCyclicRaisedStageMap R e he hue (originalThreeLevelDegreeRaise R d hd hud i) ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g (originalThreeLevelDegreeRaise R d hd hud i)) ≫
      originalCyclicRaisedStageMap R d hd hud i := by
  simp only [Category.assoc, originalCyclicOutgoingLimitMap_projection,
    originalCyclicOutgoingLimitMap_projection_assoc, originalCyclicOutgoingLimitLeg,
    awayIntegralLevelOriginalLimitMap_projection, awayIntegralLevelOriginalLimitMap_projection_assoc,
    awayIntegralLevelOriginalLimitLeg]

end VasiuICM
#print axioms VasiuICM.awayIntegralDoubleWeightedWord_projection
