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
local instance originalStageSwapSquareBaseGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapMap_square_base :
    (originalStageSwapMap R D ≫ originalStageSwapMap R D) ≫ D.baseMap = D.baseMap := by
  let M := originalStageMarkedFamily R D
  let phi := originalStageSwapAlgebra R D
  let e := originalStageSwapPullbackIso R D
  have hc := OriginalMarkedFamily.classifierAlgHom_swapPullback R M phi e
    (originalStageSwapPullbackIso_over R D) (originalStageSwapPullbackIso_origin R D)
    (originalStageSwapPullbackIso_first R D) (originalStageSwapPullbackIso_second R D)
  have hbase : (originalStageSwapMap R D ≫ originalStageSwapMap R D) ≫ D.baseMap = D.baseMap := by
    rw [Category.assoc,(originalStageSwapMap_spec R D).1]
    calc
      _ = Spec.map (CommRingCat.ofHom (phi.comp (OriginalMarkedFamily.classifierAlgHom R M.swap)).toRingHom) := by
        rw [OriginalMarkedFamily.nativeAlgHomSpec_comp,originalStageSwapAlgebra_spec]
      _ = Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R M).toRingHom) := by rw [hc]
      _ = D.baseMap := (originalStageMarkedFamily_classifier R D).trans D.baseMap_eq_spec.symm
  exact hbase

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_square_base
