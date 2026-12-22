import RequestProject.Vasiu.OriginalPrescribedStageMatrixCartesianProjections
import RequestProject.Vasiu.OriginalPrescribedStageSectionNsmulProjection
import RequestProject.Vasiu.OriginalPrescribedStageTransitionRawMatrices

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original universal Cartesian projection equation for each
lowered matrix column. No pointed homomorphism between large stage families
is constructed or kernel-converted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))

theorem originalStageMatrixTransition_projectionFirst
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixFirst R E B)).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) =
    originalStageFamilyTransitionBase R hij hthree D E ≫ (originalStageMatrixFirst R D A).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  calc
    _ = (originalStageMatrixFirst R E B).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) ≫
        G.mulByN (j.val/i.val) :=
      originalStageSection_nsmul_projection R E (originalStageMatrixFirst R E B) (j.val/i.val)
    _ = (G.matrixFirstSection E.baseMap E.first E.second B.val).val ≫ G.mulByN (j.val/i.val) := by
      rw [← Category.assoc, originalStageMatrixFirst_projection]
    _ = originalStageFamilyTransitionBase R hij hthree D E ≫
      (G.matrixFirstSection D.baseMap D.first D.second A.val).val :=
      (G.native_nsmul_val E.baseMap (j.val/i.val)
        (G.matrixFirstSection E.baseMap E.first E.second B.val)).symm.trans
        (originalStageTransition_rawMatrixFirst R hij hthree D E A B hAB).symm
    _ = _ := by rw [originalStageMatrixFirst_projection]

#print axioms originalStageMatrixTransition_projectionFirst

theorem originalStageMatrixTransition_projectionSecond
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixSecond R E B)).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) =
    originalStageFamilyTransitionBase R hij hthree D E ≫ (originalStageMatrixSecond R D A).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  calc
    _ = (originalStageMatrixSecond R E B).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) ≫
        G.mulByN (j.val/i.val) :=
      originalStageSection_nsmul_projection R E (originalStageMatrixSecond R E B) (j.val/i.val)
    _ = (G.matrixSecondSection E.baseMap E.first E.second B.val).val ≫ G.mulByN (j.val/i.val) := by
      rw [← Category.assoc, originalStageMatrixSecond_projection]
    _ = originalStageFamilyTransitionBase R hij hthree D E ≫
      (G.matrixSecondSection D.baseMap D.first D.second A.val).val :=
      (G.native_nsmul_val E.baseMap (j.val/i.val)
        (G.matrixSecondSection E.baseMap E.first E.second B.val)).symm.trans
        (originalStageTransition_rawMatrixSecond R hij hthree D E A B hAB).symm
    _ = _ := by rw [originalStageMatrixSecond_projection]

#print axioms originalStageMatrixTransition_projectionSecond

end VasiuICM.StandardModularUniversalProjectiveCurve
