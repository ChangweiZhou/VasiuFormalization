import RequestProject.Vasiu.OriginalPrescribedKernelSwapClassifierReadbacks
import RequestProject.Vasiu.OriginalPrescribedSwapKernelClassifierReadbacks
import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original stage swap intertwines two actual kernel maps whose
residual matrices are related by unsigned swap conjugation. The classifier
and all markings are computed, not assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C C' : drinfeldReductionKernel hij)
local instance kernelSwapSquareLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelSwapSquareGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

 theorem originalKernelSwap_finite_square
    (hC : C'.val.val = unsignedSwapConjugateMatrix C.val.val) :
    originalReductionKernelMap R hij hthree D C ≫ originalStageSwapMap R D =
      originalStageSwapMap R D ≫ originalReductionKernelMap R hij hthree D C' := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hfirst := originalSwapKernel_projectedFirst R hij hthree D C'
  have hsecond := originalSwapKernel_projectedSecond R hij hthree D C'
  rw [hC] at hfirst hsecond
  exact D.points_ext_of_coefficientMap
    (classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom
    (originalReductionKernelMap R hij hthree D C ≫ originalStageSwapMap R D)
    (originalStageSwapMap R D ≫ originalReductionKernelMap R hij hthree D C')
    (originalKernelSwap_classifier R hij hthree D C)
    (originalSwapKernel_classifier R hij hthree D C')
    ((originalKernelSwap_projectedFirst R hij hthree D C).trans hfirst.symm)
    ((originalKernelSwap_projectedSecond R hij hthree D C).trans hsecond.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSwap_finite_square
