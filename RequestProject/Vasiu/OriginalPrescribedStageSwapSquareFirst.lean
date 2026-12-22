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
local instance originalStageSwapSquareFirstGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapMap_square_first_readback :
    D.first.val = originalStageSwapMap R D ≫
      (OriginalMarkedFamily.classifierProjectedSection R (originalStageMarkedFamily R D).swap (originalStageIntrinsicSecond R D)).val := by
  let M := originalStageMarkedFamily R D
  let phi := originalStageSwapAlgebra R D
  let e := originalStageSwapPullbackIso R D
  have hP : D.first.val = originalStageSwapMap R D ≫
      (OriginalMarkedFamily.classifierProjectedSection R M.swap (originalStageIntrinsicSecond R D)).val := by
    have h := OriginalMarkedFamily.classifierProjectedSection_swapPullback R M phi e
      (originalStageSwapPullbackIso_over R D) (originalStageSwapPullbackIso_origin R D)
      (originalStageSwapPullbackIso_first R D) (originalStageSwapPullbackIso_second R D)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D)
      (originalStageSwapPullbackIso_intrinsicSecond R D)
    rw [originalStageIntrinsicSection_classifierProjection,originalStageSwapAlgebra_spec] at h
    exact h
  exact hP

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_square_first_readback
