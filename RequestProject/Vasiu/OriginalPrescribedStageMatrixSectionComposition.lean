import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original higher marking row composition on the unchanged stage
family. The actual full basis supplies the needed torsion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
  (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixCompLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageMatrixFirst_comp :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
      (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A) B.val =
      originalStageMatrixFirst R D (A*B) := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (originalStageMarkedFamily R D).family.toCommGroupSchemeOver
  have ht := (originalStageIntrinsic_basis R D).generators_pow_eq_one G (𝟙 _) j.two_le
  exact G.matrixFirstSection_comp (𝟙 _) (originalStageIntrinsicFirst R D)
    (originalStageIntrinsicSecond R D) ht.1 ht.2 A.val B.val

theorem originalStageMatrixSecond_comp :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
      (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A) B.val =
      originalStageMatrixSecond R D (A*B) := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (originalStageMarkedFamily R D).family.toCommGroupSchemeOver
  have ht := (originalStageIntrinsic_basis R D).generators_pow_eq_one G (𝟙 _) j.two_le
  exact G.matrixSecondSection_comp (𝟙 _) (originalStageIntrinsicFirst R D)
    (originalStageIntrinsicSecond R D) ht.1 ht.2 A.val B.val

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixFirst_comp
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixSecond_comp
