import RequestProject.Vasiu.AdjointPointKernelScalarUnits
import RequestProject.Vasiu.StandardModularHodgePeriod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-! Faithful adjoint evaluation at the matrix `I + J` (the `1+i` test),
not at `J` alone. The full algebraic Deligne-Hom orbit bridge is separate. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open ModularCurveShimura StandardModularHodgePeriod GL2Adjoint
open AffineGroupHopf GeneralLinearCoordinate

theorem hodgeMatrix_trace_zero (J : HodgeDomain) :
    Matrix.trace (J.val : HodgeMatrix) = 0 := by
  obtain ⟨g, hg⟩ := J.property
  have he := congrArg (fun z : RealGL2 => Matrix.trace (z : HodgeMatrix)) hg
  change Matrix.trace (J.val : HodgeMatrix) =
    Matrix.trace ((g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
      ((g⁻¹ : RealGL2) : HodgeMatrix)) at he
  rw [Matrix.trace_units_conj] at he
  rw [he, hImaginaryMatrix_eq_complexMultiplication]
  norm_num [complexUnitsToGL2, complexImaginaryUnit,
    complexMultiplicationMatrix, Matrix.trace_fin_two]

/-- The matrix I+J is invertible, with inverse (I−J)/2. -/
def hodgeOnePlusMatrix (J : HodgeDomain) : RealGL2 where
  val := 1 + (J.val : HodgeMatrix)
  inv := (1 / 2 : ℝ) • (1 - (J.val : HodgeMatrix))
  val_inv := by
    rw [Matrix.mul_smul]
    have he : (1 + (J.val : HodgeMatrix)) * (1 - (J.val : HodgeMatrix)) =
        (1 : HodgeMatrix) + 1 := by
      rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hodgeMatrix_sq]
      abel
    rw [he]
    ext i j
    change (1 / 2 : ℝ) * ((if i = j then 1 else 0) +
      (if i = j then 1 else 0)) = (if i = j then 1 else 0)
    split_ifs <;> norm_num
  inv_val := by
    rw [Matrix.smul_mul]
    have he : (1 - (J.val : HodgeMatrix)) * (1 + (J.val : HodgeMatrix)) =
        (1 : HodgeMatrix) + 1 := by
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hodgeMatrix_sq]
      abel
    rw [he]
    ext i j
    change (1 / 2 : ℝ) * ((if i = j then 1 else 0) +
      (if i = j then 1 else 0)) = (if i = j then 1 else 0)
    split_ifs <;> norm_num

@[simp] theorem hodgeOnePlusMatrix_trace (J : HodgeDomain) :
    Matrix.trace (hodgeOnePlusMatrix J : HodgeMatrix) = 2 := by
  change Matrix.trace (1 + (J.val : HodgeMatrix)) = 2
  rw [Matrix.trace_add, hodgeMatrix_trace_zero]
  norm_num [Matrix.trace_fin_two]

def hodgeOnePlusPoint (J : HodgeDomain) : gl2.Points ℝ :=
  (affineGroupPointsMulEquiv (Fin 2) ℚ).symm (hodgeOnePlusMatrix J)

/-- Actual represented quotient evaluation at I+J is injective. In contrast,
quotient evaluation at J itself would identify J with −J. -/
theorem adjoint_hodgeOnePlusPoint_injective :
    Function.Injective (fun J : HodgeDomain =>
      Hom.pointsMap adjointQuotient (hodgeOnePlusPoint J)) := by
  intro J K h
  dsimp only at h
  have hk : Hom.pointsMap adjointQuotient
      (hodgeOnePlusPoint J * (hodgeOnePlusPoint K)⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨u, hu⟩ := (adjointPoint_eq_one_iff_scalar ℝ _).mp hk
  have hp : hodgeOnePlusPoint J = scalarPointHom ℝ u * hodgeOnePlusPoint K := by
    rw [← hu]
    group
  have hm := congrArg (affineGroupPointsMulEquiv (Fin 2) ℚ) hp
  simp only [map_mul, scalarPointHom_matrix, hodgeOnePlusPoint,
    MulEquiv.apply_symm_apply] at hm
  have hm' : (hodgeOnePlusMatrix J : HodgeMatrix) =
      (u : ℝ) • (hodgeOnePlusMatrix K : HodgeMatrix) := by
    have hh := congrArg (fun g : RealGL2 => (g : HodgeMatrix)) hm
    change _ = Matrix.diagonal (fun _ => (u : ℝ)) * _ at hh
    simpa only [← Matrix.smul_eq_diagonal_mul] using! hh
  have ht := congrArg Matrix.trace hm'
  rw [Matrix.trace_smul, hodgeOnePlusMatrix_trace, hodgeOnePlusMatrix_trace] at ht
  have hu1 : (u : ℝ) = 1 := by change 2 = (u : ℝ) * 2 at ht; linarith
  rw [hu1, one_smul] at hm'
  apply Subtype.ext
  apply Units.ext
  exact add_left_cancel hm'

#print axioms hodgeMatrix_trace_zero
#print axioms hodgeOnePlusMatrix
#print axioms adjoint_hodgeOnePlusPoint_injective
end VasiuICM
