import RequestProject.Vasiu.OriginalPrescribedStageMatrixSectionDefinitions
import RequestProject.Vasiu.OriginalStageIntrinsicMatrixClassifierProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original Cartesian projections of the native matrix columns.
The chosen-classifier projection is already identified with the actual
universal-family pullback projection; no pointed morphism is specialized. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixCartesianProjectionLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance stageMatrixCartesianProjectionGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrix_rawFirst_projection :
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val).val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
        D.baseMap D.first D.second A.val).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [← originalStageMarkedFamily_classifierProjection R D]
  exact (classifierProjectedSection_val R (originalStageMarkedFamily R D)
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val)).symm.trans
    (originalStageIntrinsic_matrixFirst_classifierProjection R D A.val)

#print axioms originalStageMatrix_rawFirst_projection

theorem originalStageMatrixFirst_projection :
    (originalStageMatrixFirst R D A).val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
        D.baseMap D.first D.second A.val).val := by
  rw [originalStageMatrixFirst_eq]
  exact originalStageMatrix_rawFirst_projection R D A

#print axioms originalStageMatrixFirst_projection

theorem originalStageMatrix_rawSecond_projection :
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val).val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
        D.baseMap D.first D.second A.val).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [← originalStageMarkedFamily_classifierProjection R D]
  exact (classifierProjectedSection_val R (originalStageMarkedFamily R D)
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val)).symm.trans
    (originalStageIntrinsic_matrixSecond_classifierProjection R D A.val)

#print axioms originalStageMatrix_rawSecond_projection

theorem originalStageMatrixSecond_projection :
    (originalStageMatrixSecond R D A).val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
        D.baseMap D.first D.second A.val).val := by
  rw [originalStageMatrixSecond_eq]
  exact originalStageMatrix_rawSecond_projection R D A

#print axioms originalStageMatrixSecond_projection

end VasiuICM.StandardModularUniversalProjectiveCurve
