import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Assemble actual matrix units and their inverses pointwise. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

def matrixUnitPi {ι : Type*} (R : ι → Type*) [∀ v, CommRing (R v)]
    (M : ∀ v, Matrix.GeneralLinearGroup (Fin 2) (R v)) :
    Matrix.GeneralLinearGroup (Fin 2) (∀ v, R v) where
  val := fun i j v => (M v).val i j
  inv := fun i j v => (M v).inv i j
  val_inv := by
    apply Matrix.ext
    intro i j
    funext v
    by_cases h : i = j <;>
      simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply,Matrix.one_apply,
        h,if_true,if_false,Pi.one_apply,Pi.zero_apply] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) (R v) => A i j) (M v).val_inv
  inv_val := by
    apply Matrix.ext
    intro i j
    funext v
    by_cases h : i = j <;>
      simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply,Matrix.one_apply,
        h,if_true,if_false,Pi.one_apply,Pi.zero_apply] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) (R v) => A i j) (M v).inv_val

theorem matrixUnitPi_eval {ι : Type*} (R : ι → Type*) [∀ v, CommRing (R v)]
    (M : ∀ v, Matrix.GeneralLinearGroup (Fin 2) (R v)) (v : ι) :
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom R v) (matrixUnitPi R M) = M v := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

end VasiuICM
#print axioms VasiuICM.matrixUnitPi
#print axioms VasiuICM.matrixUnitPi_eval
