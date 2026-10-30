import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily

/-! Whole-section definition readbacks. These avoid reducing dependent .val
fields when later original Cartesian calculations use the named matrix row. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixDefinitionLevel : NeZero j.val := ⟨by have := j.two_le; omega⟩

theorem originalStageMatrixFirst_eq : originalStageMatrixFirst R D A =
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val := rfl

theorem originalStageMatrixSecond_eq : originalStageMatrixSecond R D A =
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
      (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixFirst_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixSecond_eq
