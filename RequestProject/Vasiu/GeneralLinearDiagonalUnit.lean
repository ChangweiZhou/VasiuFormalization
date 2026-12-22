import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-! Literal diagonal unit used to split off the determinant before SL2 lifting. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.IntegralMatrixReduction
variable {R S : Type*} [CommRing R] [CommRing S]

def diagonalUnit (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := !![u,0;0,1]
  inv := !![↑u⁻¹,0;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem diagonalUnit_det (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagonalUnit u) = u := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.det,diagonalUnit,Matrix.det_fin_two]

theorem diagonalUnit_map (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagonalUnit u) = diagonalUnit (Units.map f u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.map_apply,diagonalUnit]

end VasiuICM.IntegralMatrixReduction
#print axioms VasiuICM.IntegralMatrixReduction.diagonalUnit_det
#print axioms VasiuICM.IntegralMatrixReduction.diagonalUnit_map
