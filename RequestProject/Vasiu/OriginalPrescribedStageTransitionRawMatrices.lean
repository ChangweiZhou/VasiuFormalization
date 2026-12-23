import RequestProject.Vasiu.OriginalPrescribedStageFamilyBaseChangeIso
import RequestProject.Vasiu.OriginalPrescribedRawGeneratorLowerTorsion
import RequestProject.Vasiu.DrinfeldMatrixSectionLowerMapReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Matrix-labelled primitive universal sections under the ACTUAL original
stage transition. Only the original universal group over R occurs here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageRawMatrixLevelI : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local instance stageRawMatrixLevelJ : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalStageTransition_rawMatrixFirst
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    originalStageFamilyTransitionBase R hij hthree D E ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection D.baseMap D.first D.second A.val).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val)
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection E.baseMap E.first E.second B.val)).val := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [originalStageFamilyTransitionBase, originalPrescribedDrinfeldTransition_spec]
  have ht := originalStageRawGenerator_lower_torsion R (i := i) (j := j) E hij
  exact (universalAbelianScheme R).toCommGroupSchemeOver.matrixFirst_lower_map_readback
    (n := i.val) (m := j.val) D.baseMap E.baseMap
    (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
    (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) hij
    D.first D.second E.first E.second (j.val/i.val)
    (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E)
    (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E) ht.1 ht.2
    A.val B.val (congrArg Units.val hAB)

#print axioms originalStageTransition_rawMatrixFirst

theorem originalStageTransition_rawMatrixSecond
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    originalStageFamilyTransitionBase R hij hthree D E ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection D.baseMap D.first D.second A.val).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val)
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection E.baseMap E.first E.second B.val)).val := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  rw [originalStageFamilyTransitionBase, originalPrescribedDrinfeldTransition_spec]
  have ht := originalStageRawGenerator_lower_torsion R (i := i) (j := j) E hij
  exact (universalAbelianScheme R).toCommGroupSchemeOver.matrixSecond_lower_map_readback
    (n := i.val) (m := j.val) D.baseMap E.baseMap
    (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
    (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) hij
    D.first D.second E.first E.second (j.val/i.val)
    (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E)
    (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E) ht.1 ht.2
    A.val B.val (congrArg Units.val hAB)

#print axioms originalStageTransition_rawMatrixSecond

end VasiuICM.StandardModularUniversalProjectiveCurve
