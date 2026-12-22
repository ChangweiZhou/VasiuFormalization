import RequestProject.Vasiu.OriginalPrescribedStageMatrixKernelReadbacks
import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The arbitrary GL classifier point agrees with the ALREADY CONSTRUCTED
principal-three stage action on its literal finite kernel. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (C : drinfeldReductionKernel hthree)

theorem originalStageMatrixMap_kernel :
    originalStageMatrixMap R D hthree C.val =
      originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
        (j := j) hthree (dvd_refl 3) D C := by
  exact D.points_ext_of_coefficientMap (algebraMap (CoordinateRing R) D.carrier) _ _
    ((originalStageMatrixMap_kernel_over R D hthree C).trans D.baseMap_eq_spec)
    ((originalReductionKernelMap_over R (i := (originalUnitDrinfeldLevelThree R).val)
      (j := j) hthree (dvd_refl 3) D C).trans D.baseMap_eq_spec)
    ((originalStageMatrixMap_kernel_first R D hthree C).trans
      (originalReductionKernelMap_first R (i := (originalUnitDrinfeldLevelThree R).val)
        (j := j) hthree (dvd_refl 3) D C).symm)
    ((originalStageMatrixMap_kernel_second R D hthree C).trans
      (originalReductionKernelMap_second R (i := (originalUnitDrinfeldLevelThree R).val)
        (j := j) hthree (dvd_refl 3) D C).symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_kernel
