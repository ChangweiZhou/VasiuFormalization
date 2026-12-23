import RequestProject.Vasiu.OriginalClassifierPointMatrixSwap
import RequestProject.Vasiu.OriginalStageIntrinsicMatrixClassifierProjection
import RequestProject.Vasiu.OriginalCyclicKernelGroundMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual kernel action followed by the actual classifier swap. All
coefficient and ordered column laws are produced on the original stage. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
local instance kernelSwapReadbackLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelSwapReadbackGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

private theorem kernelSwap_classifier_input :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalStageMarkedFamily R D)).toRingHom) =
      Spec.map (CommRingCat.ofHom (originalCyclicKernelGroundMap R hij hthree D C).toRingHom) ≫
        originalStageCoefficientMap R D := by
  rw [originalStageMarkedFamily_classifier, originalCyclicKernelGroundMap_spec]
  have h := originalReductionKernelMap_over R hij hthree D C
  rw [D.baseMap_eq_spec] at h
  exact h.symm

theorem originalKernelSwap_classifier :
    (originalReductionKernelMap R hij hthree D C ≫ originalStageSwapMap R D) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom) := by
  simpa only [originalCyclicKernelGroundMap_spec] using!
    classifierPoint_swap_coefficient R D (originalStageMarkedFamily R D)
      (originalCyclicKernelGroundMap R hij hthree D C) (kernelSwap_classifier_input R hij hthree D C)

theorem originalKernelSwap_projectedFirst :
    (originalReductionKernelMap R hij hthree D C ≫ originalStageSwapMap R D) ≫ D.first.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
          (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
          (unsignedSwapConjugateMatrix C.val.val))).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hV := (originalStageIntrinsic_matrixSecond_classifierProjection R D C.val.val).trans
    (originalReductionKernelMap_second R hij hthree D C).symm
  have hV' : (classifierProjectedSection R (originalStageMarkedFamily R D)
      ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
        (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C.val.val)).val =
      Spec.map (CommRingCat.ofHom (originalCyclicKernelGroundMap R hij hthree D C).toRingHom) ≫ D.second.val := by
    rw [originalCyclicKernelGroundMap_spec]
    exact hV
  simpa only [originalCyclicKernelGroundMap_spec] using!
    classifierPoint_swap_matrixFirst R D (originalStageMarkedFamily R D)
      (originalCyclicKernelGroundMap R hij hthree D C) (kernelSwap_classifier_input R hij hthree D C)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C.val.val hV'

theorem originalKernelSwap_projectedSecond :
    (originalReductionKernelMap R hij hthree D C ≫ originalStageSwapMap R D) ≫ D.second.val =
      (classifierProjectedSection R (originalStageMarkedFamily R D).swap
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
          (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
          (unsignedSwapConjugateMatrix C.val.val))).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hU := (originalStageIntrinsic_matrixFirst_classifierProjection R D C.val.val).trans
    (originalReductionKernelMap_first R hij hthree D C).symm
  have hU' : (classifierProjectedSection R (originalStageMarkedFamily R D)
      ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
        (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C.val.val)).val =
      Spec.map (CommRingCat.ofHom (originalCyclicKernelGroundMap R hij hthree D C).toRingHom) ≫ D.first.val := by
    rw [originalCyclicKernelGroundMap_spec]
    exact hU
  simpa only [originalCyclicKernelGroundMap_spec] using!
    classifierPoint_swap_matrixSecond R D (originalStageMarkedFamily R D)
      (originalCyclicKernelGroundMap R hij hthree D C) (kernelSwap_classifier_input R hij hthree D C)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) C.val.val hU'

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSwap_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSwap_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSwap_projectedSecond
