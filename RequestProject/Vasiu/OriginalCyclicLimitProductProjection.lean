import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal projections of two actual cyclic operations on the SAME limit.
No multiplicativity or quotient-composition premise is used here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
  (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))

theorem originalCyclicLimitProduct_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalCyclicOutgoingLimitMap R e he hue ≫ originalCyclicOutgoingLimitMap R d hd hud) ≫
      originalPrescribedDrinfeldLimitProjection R i =
    originalPrescribedDrinfeldLimitProjection R
      (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)) ≫
    originalCyclicRaisedStageMap R e he hue (originalThreeLevelDegreeRaise R d hd hud i) ≫
    originalCyclicRaisedStageMap R d hd hud i := by
  simp only [Category.assoc, originalCyclicOutgoingLimitMap_projection,
    originalCyclicOutgoingLimitMap_projection_assoc, originalCyclicOutgoingLimitLeg]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicLimitProduct_projection
