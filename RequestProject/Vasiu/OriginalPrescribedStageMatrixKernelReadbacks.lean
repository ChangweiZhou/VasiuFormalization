import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint
import RequestProject.Vasiu.OriginalMarkedClassifierMatrixIdentity
import RequestProject.Vasiu.OriginalStageIntrinsicMatrixClassifierProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionMap
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! For actual mod-three kernel matrices, the NEW arbitrary-matrix point
recovers the literal old coefficient and matrix labels. No extension equality
is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (C : drinfeldReductionKernel hthree)
local instance stageMatrixKernelLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance stageMatrixKernelGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_kernel_over :
    originalStageMatrixMap R D hthree C.val ≫ D.baseMap = D.baseMap := by
  rw [(originalStageMatrixMap_spec R D hthree C.val).1]
  have hc := classifier_matrix_one R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) C.val) C.property
  change Spec.map (CommRingCat.ofHom (classifierAlgHom R
    ((originalStageMarkedFamily R D).matrix _)).toRingHom) = _
  rw [hc, originalStageMarkedFamily_classifier]
  exact D.baseMap_eq_spec.symm

theorem originalStageMatrixMap_kernel_first :
    originalStageMatrixMap R D hthree C.val ≫ D.first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
        D.baseMap D.first D.second C.val.val).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have h := classifierProjected_matrix_one R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) C.val) C.property
    (originalStageMatrixFirst R D C.val)
  exact (originalStageMatrixMap_spec R D hthree C.val).2.1.trans
    (h.trans (originalStageIntrinsic_matrixFirst_classifierProjection R D C.val.val))

theorem originalStageMatrixMap_kernel_second :
    originalStageMatrixMap R D hthree C.val ≫ D.second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
        D.baseMap D.first D.second C.val.val).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have h := classifierProjected_matrix_one R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) C.val) C.property
    (originalStageMatrixSecond R D C.val)
  exact (originalStageMatrixMap_spec R D hthree C.val).2.2.trans
    (h.trans (originalStageIntrinsic_matrixSecond_classifierProjection R D C.val.val))

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_kernel_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_kernel_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_kernel_second
