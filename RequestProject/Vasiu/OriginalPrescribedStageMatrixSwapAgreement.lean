import RequestProject.Vasiu.OriginalPrescribedStageMatrixSwapReadbacks
import RequestProject.Vasiu.OriginalPrescribedStageSwapPoint
import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The new arbitrary-GL classifier map at the ACTUAL unsigned J equals the
previously produced stage swap. The agreement is proved, not imposed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
local instance stageMatrixSwapAgreementGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_unsignedSwap :
    originalStageMatrixMap R D hthree (unsignedSwapMatrixUnit (ZMod j.val)) = originalStageSwapMap R D :=
  D.points_ext_of_coefficientMap
    (classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom _ _
    (originalStageMatrixMap_unsignedSwap_classifier R D hthree)
    (originalStageSwapMap_spec R D).1
    ((originalStageMatrixMap_unsignedSwap_first R D hthree).trans (originalStageSwapMap_spec R D).2.1.symm)
    ((originalStageMatrixMap_unsignedSwap_second R D hthree).trans (originalStageSwapMap_spec R D).2.2.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_unsignedSwap
