import RequestProject.Vasiu.DrinfeldMatrixSectionBaseEquality
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedCombinations
import RequestProject.Vasiu.OriginalPrescribedStageClassifierReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Matrix-labelled intrinsic sections of the SAME original stage project
back to its literal universal matrix labels, with original base map retained. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalStageMatrixProjectionGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {n : ℕ} [NeZero n] (C : Matrix (Fin 2) (Fin 2) (ZMod n))

theorem originalStageIntrinsic_matrixFirst_classifierProjection :
    (classifierProjectedSection R (originalStageMarkedFamily R D)
      ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
        (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C)).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection D.baseMap D.first D.second C).val := by
  rw [classifierProjected_matrixFirst]
  apply (universalAbelianScheme R).toCommGroupSchemeOver.matrixFirst_val_of_base_eq
    ((originalStageMarkedFamily_classifier R D).trans D.baseMap_eq_spec.symm)
  · exact originalStageIntrinsicSection_classifierProjection R D D.first
  · exact originalStageIntrinsicSection_classifierProjection R D D.second

theorem originalStageIntrinsic_matrixSecond_classifierProjection :
    (classifierProjectedSection R (originalStageMarkedFamily R D)
      ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
        (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C)).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection D.baseMap D.first D.second C).val := by
  rw [classifierProjected_matrixSecond]
  apply (universalAbelianScheme R).toCommGroupSchemeOver.matrixSecond_val_of_base_eq
    ((originalStageMarkedFamily_classifier R D).trans D.baseMap_eq_spec.symm)
  · exact originalStageIntrinsicSection_classifierProjection R D D.first
  · exact originalStageIntrinsicSection_classifierProjection R D D.second

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_matrixFirst_classifierProjection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_matrixSecond_classifierProjection
