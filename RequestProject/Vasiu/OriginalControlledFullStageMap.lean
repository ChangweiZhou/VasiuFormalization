import RequestProject.Vasiu.OriginalControlledFullOpen
import RequestProject.Vasiu.ActualControlledStageOpen
import RequestProject.Reuse.ControlledOpenRestriction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (j : Under i)

theorem originalControlledProjection_comp :
    originalPrescribedDrinfeldLimitProjection R j.right ≫ actualControlledStageMap R i j =
      originalPrescribedDrinfeldLimitProjection R i := by
  change Spec.map (colimit.ι (originalPrescribedDrinfeldRingDiagram R) j.right) ≫
    Spec.map ((originalPrescribedDrinfeldRingDiagram R).map j.hom) = _
  rw [← Spec.map_comp, colimit.w]
  rfl

theorem originalControlledFullOpen_eq_stagePreimage :
    originalControlledFullOpen R i O =
      originalPrescribedDrinfeldLimitProjection R j.right ⁻¹ᵁ actualControlledStageOpen R i O j := by
  change originalPrescribedDrinfeldLimitProjection R i ⁻¹ᵁ originalSaturatedStageOpen R i O =
    originalPrescribedDrinfeldLimitProjection R j.right ⁻¹ᵁ
      (actualControlledStageMap R i j ⁻¹ᵁ originalSaturatedStageOpen R i O)
  rw [← originalControlledProjection_comp R i j]
  rfl

def originalControlledFullStageMap : (originalControlledFullOpen R i O).toScheme ⟶
    (actualControlledStageOpen R i O j).toScheme :=
  restrictionMapOfOpenEq (originalPrescribedDrinfeldLimitProjection R j.right)
    (originalControlledFullOpen R i O) (actualControlledStageOpen R i O j)
    (originalControlledFullOpen_eq_stagePreimage R i O j)

theorem originalControlledFullStageMap_fac :
    originalControlledFullStageMap R i O j ≫ (actualControlledStageOpen R i O j).ι =
      (originalControlledFullOpen R i O).ι ≫ originalPrescribedDrinfeldLimitProjection R j.right :=
  restrictionMapOfOpenEq_fac _ _ _ _

theorem originalControlledFullStageMap_isPullback :
    IsPullback (originalControlledFullStageMap R i O j)
      (originalControlledFullOpen R i O).ι (actualControlledStageOpen R i O j).ι
      (originalPrescribedDrinfeldLimitProjection R j.right) :=
  restrictionMapOfOpenEq_isPullback _ _ _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalControlledFullOpen_eq_stagePreimage
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalControlledFullStageMap_isPullback
