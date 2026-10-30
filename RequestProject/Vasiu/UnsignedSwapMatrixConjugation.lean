import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The unsigned ordered-basis swap, not the symplectic signed Weyl matrix. -/
noncomputable section
namespace VasiuICM

def unsignedSwapMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

theorem unsignedSwapMatrix_mul_self (R : Type*) [CommRing R] :
    unsignedSwapMatrix R * unsignedSwapMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unsignedSwapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

def unsignedSwapMatrixUnit (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := unsignedSwapMatrix R
  inv := unsignedSwapMatrix R
  val_inv := unsignedSwapMatrix_mul_self R
  inv_val := unsignedSwapMatrix_mul_self R

@[simp] theorem unsignedSwapMatrixUnit_inv (R : Type*) [CommRing R] :
    (unsignedSwapMatrixUnit R)⁻¹ = unsignedSwapMatrixUnit R := by
  apply Units.ext
  rfl

def unsignedSwapConjugate (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 2) R :=
  (MulAut.conj (unsignedSwapMatrixUnit R)).toMonoidHom

theorem unsignedSwapConjugate_apply (R : Type*) [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    unsignedSwapConjugate R A = unsignedSwapMatrixUnit R * A * unsignedSwapMatrixUnit R := by
  change unsignedSwapMatrixUnit R * A * (unsignedSwapMatrixUnit R)⁻¹ = _
  rw [unsignedSwapMatrixUnit_inv]

theorem unsignedSwapConjugate_val_apply (R : Type*) [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin 2) :
    (unsignedSwapConjugate R A).val i j = A.val i.rev j.rev := by
  rw [unsignedSwapConjugate_apply]
  change ((unsignedSwapMatrix R * A.val) * unsignedSwapMatrix R) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [unsignedSwapMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.rev, Matrix.vecMul, dotProduct]

theorem unsignedSwapMatrixUnit_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (unsignedSwapMatrixUnit R) = unsignedSwapMatrixUnit S := by
  apply Units.ext
  ext i j
  change f (unsignedSwapMatrix R i j) = unsignedSwapMatrix S i j
  fin_cases i <;> fin_cases j <;> simp [unsignedSwapMatrix]

theorem unsignedSwapConjugate_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup.map f (unsignedSwapConjugate R A) =
      unsignedSwapConjugate S (Matrix.GeneralLinearGroup.map f A) := by
  rw [unsignedSwapConjugate_apply, unsignedSwapConjugate_apply,
    map_mul, map_mul, unsignedSwapMatrixUnit_map]

end VasiuICM
#print axioms VasiuICM.unsignedSwapConjugate_val_apply
#print axioms VasiuICM.unsignedSwapConjugate_map
