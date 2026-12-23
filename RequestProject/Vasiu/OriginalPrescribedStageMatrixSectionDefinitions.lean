import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Whole-section definition readbacks. These avoid reducing dependent .val
fields when later original Cartesian calculations use the named matrix row. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixDefinitionLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageMatrixFirst_eq : originalStageMatrixFirst R D A =
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val := rfl

theorem originalStageMatrixSecond_eq : originalStageMatrixSecond R D A =
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixFirst_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixSecond_eq
