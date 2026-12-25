import RequestProject.Vasiu.OriginalPrescribedStageMatrixKernelRestriction
import RequestProject.Vasiu.OriginalPrescribedDrinfeldQuotientDescent

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! The matrix map of a stage by an element of the reduction kernel of any lower level
`i ∣ j` (with `3 ∣ i`) is the reduction-kernel map used by the quotient descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val) (E : OriginalPrescribedDrinfeldAlgebra R j)

/-- An element of the reduction kernel to level `i` lies in the reduction kernel to level `3`. -/
def reductionKernelToThree (C : drinfeldReductionKernel hij) :
    drinfeldReductionKernel (hthree.trans hij) :=
  ⟨C.val, by
    change Matrix.GeneralLinearGroup.map (ZMod.castHom (hthree.trans hij) (ZMod 3)) C.val = 1
    have hc : ZMod.castHom (hthree.trans hij) (ZMod 3) =
        (ZMod.castHom hthree (ZMod 3)).comp (ZMod.castHom hij (ZMod i.val)) :=
      Subsingleton.elim _ _
    have hk : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) C.val = 1 := C.property
    apply Units.ext
    ext a b
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val) =>
      ZMod.castHom hthree (ZMod 3) ((M : Matrix (Fin 2) (Fin 2) (ZMod i.val)) a b)) hk
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at h1 ⊢
    rw [hc, RingHom.comp_apply, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]⟩

theorem originalStageMatrixMap_eq_reductionKernelMap (C : drinfeldReductionKernel hij) :
    originalStageMatrixMap R E (hthree.trans hij) C.val =
      originalReductionKernelMap R hij hthree E C := by
  let C3 := reductionKernelToThree R hij hthree C
  exact E.points_ext_of_coefficientMap (algebraMap (CoordinateRing R) E.carrier) _ _
    ((originalStageMatrixMap_kernel_over R E (hthree.trans hij) C3).trans E.baseMap_eq_spec)
    ((originalReductionKernelMap_over R hij hthree E C).trans E.baseMap_eq_spec)
    ((originalStageMatrixMap_kernel_first R E (hthree.trans hij) C3).trans
      (originalReductionKernelMap_first R hij hthree E C).symm)
    ((originalStageMatrixMap_kernel_second R E (hthree.trans hij) C3).trans
      (originalReductionKernelMap_second R hij hthree E C).symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_eq_reductionKernelMap
