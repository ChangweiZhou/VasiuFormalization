import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeKernelReindexReadbacks
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionCombinations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal native matrix columns after the actual original kernel action.
This is the original finite source needed for restricted diagonal conjugation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (E : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
local instance nativeKernelMatrixReadbackLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageNativeKernelCoefficientSection_matrixFirst :
    originalStageNativeKernelCoefficientSection R hij hthree E C E.first =
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).matrixFirstSection
        (𝟙 _) (originalStageNativeFirst R E) (originalStageNativeSecond R E) C.val.val := by
  rw [originalStageNativeKernelCoefficientSection_first]
  exact originalStageNativeSection_linComb R E E.first E.second (C.val.val 0 0).val
    (C.val.val 1 0).val

theorem originalStageNativeKernelCoefficientSection_matrixSecond :
    originalStageNativeKernelCoefficientSection R hij hthree E C E.second =
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).matrixSecondSection
        (𝟙 _) (originalStageNativeFirst R E) (originalStageNativeSecond R E) C.val.val := by
  rw [originalStageNativeKernelCoefficientSection_second]
  exact originalStageNativeSection_linComb R E E.first E.second (C.val.val 0 1).val
    (C.val.val 1 1).val

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_matrixFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_matrixSecond
