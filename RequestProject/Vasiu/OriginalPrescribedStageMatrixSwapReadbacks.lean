import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint
import RequestProject.Vasiu.OriginalPrescribedStageMatrixSwapSections
import RequestProject.Vasiu.OriginalMarkedClassifierMatrixSwap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact new-classifier and ordered section readbacks at unsigned J,
compared to the already defined actual stage swap. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
local instance stageMatrixSwapGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_unsignedSwap_classifier :
    originalStageMatrixMap R D hthree (unsignedSwapMatrixUnit (ZMod j.val)) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom) := by
  have hc := classifier_matrix_swap R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (unsignedSwapMatrixUnit (ZMod j.val)))
    (unsignedSwapMatrixUnit_map (ZMod.castHom hthree (ZMod 3)))
  exact (originalStageMatrixMap_spec R D hthree (unsignedSwapMatrixUnit (ZMod j.val))).1.trans
    (congrArg (fun c : CoordinateRing R →ₐ[R] D.carrier => Spec.map (CommRingCat.ofHom c.toRingHom)) hc)

theorem originalStageMatrixMap_unsignedSwap_first :
    originalStageMatrixMap R D hthree (unsignedSwapMatrixUnit (ZMod j.val)) ≫ D.first.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap (originalStageIntrinsicSecond R D)).val :=
  (originalStageMatrixMap_spec R D hthree (unsignedSwapMatrixUnit (ZMod j.val))).2.1.trans
    (classifierProjected_matrix_swap R (originalStageMarkedFamily R D)
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (unsignedSwapMatrixUnit (ZMod j.val)))
      (unsignedSwapMatrixUnit_map (ZMod.castHom hthree (ZMod 3))) _ _
      (originalStageMatrixFirst_unsignedSwap R D))

theorem originalStageMatrixMap_unsignedSwap_second :
    originalStageMatrixMap R D hthree (unsignedSwapMatrixUnit (ZMod j.val)) ≫ D.second.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap (originalStageIntrinsicFirst R D)).val :=
  (originalStageMatrixMap_spec R D hthree (unsignedSwapMatrixUnit (ZMod j.val))).2.2.trans
    (classifierProjected_matrix_swap R (originalStageMarkedFamily R D)
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (unsignedSwapMatrixUnit (ZMod j.val)))
      (unsignedSwapMatrixUnit_map (ZMod.castHom hthree (ZMod 3))) _ _
      (originalStageMatrixSecond_unsignedSwap R D))

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_unsignedSwap_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_unsignedSwap_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_unsignedSwap_second
