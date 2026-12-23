import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeKernelCoefficientSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual coefficient pullback of the original first and second markings is
exactly their original matrix-column section, transported to the SAME native
curve. No marking correspondence is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (E : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
local instance nativeKernelReadbackLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageNativeKernelCoefficientSection_first :
    originalStageNativeKernelCoefficientSection R hij hthree E C E.first =
      originalStageNativeSection R E
        ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
          E.baseMap E.first E.second C.val.val) := by
  rw [originalStageNativeKernelCoefficientSection_eq]
  congr 1
  apply Subtype.ext
  exact originalReductionKernelMap_first R hij hthree E C

theorem originalStageNativeKernelCoefficientSection_second :
    originalStageNativeKernelCoefficientSection R hij hthree E C E.second =
      originalStageNativeSection R E
        ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
          E.baseMap E.first E.second C.val.val) := by
  rw [originalStageNativeKernelCoefficientSection_eq]
  congr 1
  apply Subtype.ext
  exact originalReductionKernelMap_second R hij hthree E C

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_second
