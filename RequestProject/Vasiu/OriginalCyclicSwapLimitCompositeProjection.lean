import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMap
import RequestProject.Vasiu.OriginalPrescribedSwapLimitIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal projection of the SAME-limit fourfold operation. It uses the
actual degree-raised original stages, not a different inverse-limit carrier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

theorem originalCyclicSwapLimitComposite_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedSwapLimitMap R ≫
      originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedSwapLimitMap R) ≫
        originalPrescribedDrinfeldLimitProjection R i =
    originalPrescribedDrinfeldLimitProjection R
      (originalThreeLevelDegreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i)) ≫
    originalCyclicRaisedStageMap R d hd hu (originalThreeLevelDegreeRaise R d hd hu i) ≫
    originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R
      (originalThreeLevelDegreeRaise R d hd hu i).val (originalThreeLevelDegreeRaise R d hd hu i).property) ≫
    originalCyclicRaisedStageMap R d hd hu i ≫
    originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R i.val i.property) := by
  simp only [Category.assoc,originalPrescribedSwapLimitMap_projection,
    originalPrescribedSwapLimitMap_projection_assoc,originalPrescribedSwapLimitLeg,
    originalCyclicOutgoingLimitMap_projection,originalCyclicOutgoingLimitMap_projection_assoc,
    originalCyclicOutgoingLimitLeg]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicSwapLimitComposite_projection
