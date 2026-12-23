import RequestProject.Vasiu.OriginalClassifierPointMatrixMap
import RequestProject.Vasiu.OriginalPrescribedKernelSwapClassifierReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The reverse side of the original swap/kernel square, split into opaque
coefficient and ordered-column equations on the SAME chosen classifier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
local instance swapKernelReadbackLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance swapKernelReadbackGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalSwapKernel_classifier :
    (originalStageSwapMap R D ≫ originalReductionKernelMap R hij hthree D C) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom) := by
  rw [Category.assoc, originalReductionKernelMap_over]
  exact (originalStageSwapMap_spec R D).1

theorem originalSwapKernel_projectedFirst :
    (originalStageSwapMap R D ≫ originalReductionKernelMap R hij hthree D C) ≫ D.first.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
          (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D) C.val.val)).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [Category.assoc, originalReductionKernelMap_first]
  exact classifierPoint_matrixFirst_map R D (originalStageMarkedFamily R D).swap
    (originalStageSwapMap R D) (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
    (originalStageSwapMap_spec R D).1 (originalStageSwapMap_spec R D).2.1
      (originalStageSwapMap_spec R D).2.2 C.val.val

theorem originalSwapKernel_projectedSecond :
    (originalStageSwapMap R D ≫ originalReductionKernelMap R hij hthree D C) ≫ D.second.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
          (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D) C.val.val)).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [Category.assoc, originalReductionKernelMap_second]
  exact classifierPoint_matrixSecond_map R D (originalStageMarkedFamily R D).swap
    (originalStageSwapMap R D) (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
    (originalStageSwapMap_spec R D).1 (originalStageSwapMap_spec R D).2.1
      (originalStageSwapMap_spec R D).2.2 C.val.val

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSwapKernel_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSwapKernel_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSwapKernel_projectedSecond
