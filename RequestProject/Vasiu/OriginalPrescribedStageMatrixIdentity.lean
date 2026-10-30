import RequestProject.Vasiu.OriginalPrescribedStageMatrixKernelRestriction
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionLaws

/-! The identity matrix gives the actual identity on the original stage,
via the proved restriction to the already checked finite kernel action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)

theorem originalStageMatrixMap_one : originalStageMatrixMap R D hthree 1 = 𝟙 _ :=
  (originalStageMatrixMap_kernel R D hthree (1 : drinfeldReductionKernel hthree)).trans
    (originalReductionKernelMap_one R (i := (originalUnitDrinfeldLevelThree R).val)
      (j := j) hthree (dvd_refl 3) D)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_one
