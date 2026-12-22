import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Data.ZMod.Basic

/-! Literal diagonal(1,d) relations, preserved and reflected by scalar maps.
No invertibility of d is required in the integral coefficient ring. -/
noncomputable section
namespace VasiuICM

def weightedDiagonalTwo {R : Type*} [CommRing R] (d : ℕ) :
    Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, (d : R)]

theorem weightedDiagonalTwo_relation_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (H H' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo d * H' = H * weightedDiagonalTwo d) :
    weightedDiagonalTwo d * H'.map f = H.map f * weightedDiagonalTwo d := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) h
  have hh := congrArg f hij
  fin_cases i <;> fin_cases j <;>
    simpa [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal] using! hh

theorem weightedDiagonalTwo_relation_of_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (d : ℕ) (H H' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo d * H'.map f = H.map f * weightedDiagonalTwo d) :
    weightedDiagonalTwo d * H' = H * weightedDiagonalTwo d := by
  ext i j
  apply hf
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) h
  fin_cases i <;> fin_cases j <;>
    simpa [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal] using! hij

theorem weightedDiagonalTwo_relation_lowerLeft
    {R : Type*} [CommRing R] (d : ℕ) (H H' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo d * H' = H * weightedDiagonalTwo d) :
    H 1 0 = (d : R) * H' 1 0 := by
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
  simpa [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal] using! hh.symm

theorem weightedDiagonalTwo_relation_residue_lowerLeft
    {R : Type*} [CommRing R] (d : ℕ) (f : R →+* ZMod d)
    (H H' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo d * H' = H * weightedDiagonalTwo d) :
    (H.map f) 1 0 = 0 := by
  change f (H 1 0) = 0
  rw [weightedDiagonalTwo_relation_lowerLeft d H H' h]
  simp

end VasiuICM
#print axioms VasiuICM.weightedDiagonalTwo_relation_map
#print axioms VasiuICM.weightedDiagonalTwo_relation_of_map
#print axioms VasiuICM.weightedDiagonalTwo_relation_residue_lowerLeft
