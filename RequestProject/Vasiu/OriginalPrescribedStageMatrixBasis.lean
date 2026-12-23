import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual full higher basis and literal lower-three matrix marking on the
SAME original stage. No torsion or matrix-lowering assumption is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance stageMatrixBasisLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageMatrix_basis (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.IsDrinfeldBasisOver j.val (𝟙 _)
      (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A) :=
  (originalStageIntrinsic_basis R D).matrix
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver j.two_le A

theorem originalStageMatrix_lower_first (hthree : 3 ∣ j.val)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/3) (originalStageMatrixFirst R D A) =
      (originalStageMatrixMarkedFamily R D hthree A).first := by
  let M := originalStageMarkedFamily R D
  let G := M.family.toCommGroupSchemeOver
  have ht := M.basis.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
      (originalStageIntrinsicFirst R D)))^3=1 := by
    rw [originalStageIntrinsic_lower_first]
    exact ht.1
  have hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
      (originalStageIntrinsicSecond R D)))^3=1 := by
    rw [originalStageIntrinsic_lower_second]
    exact ht.2
  change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
    (G.matrixFirstSection (𝟙 _) (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val) =
      G.matrixFirstSection (𝟙 _) M.first M.second (A.val.map (ZMod.castHom hthree (ZMod 3)))
  rw [G.matrixFirstSection_lower_reduction (𝟙 _) hthree _ _ _ hP hQ,
    originalStageIntrinsic_lower_first, originalStageIntrinsic_lower_second]

theorem originalStageMatrix_lower_second (hthree : 3 ∣ j.val)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/3) (originalStageMatrixSecond R D A) =
      (originalStageMatrixMarkedFamily R D hthree A).second := by
  let M := originalStageMarkedFamily R D
  let G := M.family.toCommGroupSchemeOver
  have ht := M.basis.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
      (originalStageIntrinsicFirst R D)))^3=1 := by
    rw [originalStageIntrinsic_lower_first]
    exact ht.1
  have hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
      (originalStageIntrinsicSecond R D)))^3=1 := by
    rw [originalStageIntrinsic_lower_second]
    exact ht.2
  change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/3)
    (G.matrixSecondSection (𝟙 _) (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val) =
      G.matrixSecondSection (𝟙 _) M.first M.second (A.val.map (ZMod.castHom hthree (ZMod 3)))
  rw [G.matrixSecondSection_lower_reduction (𝟙 _) hthree _ _ _ hP hQ,
    originalStageIntrinsic_lower_first, originalStageIntrinsic_lower_second]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_basis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_lower_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_lower_second
