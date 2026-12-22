import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackMarkings
import RequestProject.Vasiu.OriginalMarkedSwapPullbackClassifier
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Two actual reclassifications after exchanging the markings recover the
original point. This is not a supplied inverse or a rational-coordinate formula. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalStageSwapSquareSecondGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapMap_square_second_readback :
    D.second.val = originalStageSwapMap R D ≫
      (OriginalMarkedFamily.classifierProjectedSection R (originalStageMarkedFamily R D).swap (originalStageIntrinsicFirst R D)).val := by
  let M := originalStageMarkedFamily R D
  let phi := originalStageSwapAlgebra R D
  let e := originalStageSwapPullbackIso R D
  have hQ : D.second.val = originalStageSwapMap R D ≫
      (OriginalMarkedFamily.classifierProjectedSection R M.swap (originalStageIntrinsicFirst R D)).val := by
    have h := OriginalMarkedFamily.classifierProjectedSection_swapPullback R M phi e
      (originalStageSwapPullbackIso_over R D) (originalStageSwapPullbackIso_origin R D)
      (originalStageSwapPullbackIso_first R D) (originalStageSwapPullbackIso_second R D)
      (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
      (originalStageSwapPullbackIso_intrinsicFirst R D)
    rw [originalStageIntrinsicSection_classifierProjection,originalStageSwapAlgebra_spec] at h
    exact h
  exact hQ

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_square_second_readback
