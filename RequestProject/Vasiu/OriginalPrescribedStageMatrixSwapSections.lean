import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.NativeUnsignedSwapMatrixSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The arbitrary-matrix stage's actual higher sections at unsigned J are
the original ordered sections exchanged, without a classifier normalization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageMatrixFirst_unsignedSwap :
    originalStageMatrixFirst R D (unsignedSwapMatrixUnit (ZMod j.val)) = originalStageIntrinsicSecond R D := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  exact (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection_unsignedSwap
    (𝟙 _) (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) j.two_le

theorem originalStageMatrixSecond_unsignedSwap :
    originalStageMatrixSecond R D (unsignedSwapMatrixUnit (ZMod j.val)) = originalStageIntrinsicFirst R D := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  exact (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection_unsignedSwap
    (𝟙 _) (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) j.two_le

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixFirst_unsignedSwap
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixSecond_unsignedSwap
