import RequestProject.Vasiu.DeligneOnePlusImaginaryEvaluation

/-! The original Deligne inclusion has matrix aI+bJ0 over every real algebra.
This is an algebraic universal-point statement, not a real-point density claim. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura
variable {B : Type} [CommRing B] [Algebra ℝ B]

/-- The actual inclusion matrix over an arbitrary real coefficient algebra. -/
def delignePointMatrix (x : DeligneTorus.affineGroup.Points B) :
    Matrix.GeneralLinearGroup (Fin 2) B :=
  affineGroupPointsMulEquiv (Fin 2) ℝ (Hom.pointsMap DeligneTorus.inclusion x)

theorem delignePointMatrix_linear_shape (x : DeligneTorus.affineGroup.Points B) :
    (delignePointMatrix x : Matrix (Fin 2) (Fin 2) B) =
      (delignePointMatrix x 0 0) • (1 : Matrix (Fin 2) (Fin 2) B) +
      (delignePointMatrix x 1 0) •
        (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ B) := by
  have hm := (DeligneTorus.mem_closedSubgroup_points_iff_matrix_shape
    (Hom.pointsMap DeligneTorus.inclusion x)).mp ⟨x, rfl⟩
  change delignePointMatrix x 0 0 = delignePointMatrix x 1 1 ∧
    delignePointMatrix x 0 1 = -delignePointMatrix x 1 0 at hm
  rw [hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, complexUnitsToGL2, complexImaginaryUnit,
      complexMultiplicationMatrix, hm.1, hm.2]

/-- Conjugation of the actual universal matrix depends only on conjugation
of J0. This applies in particular to the universal Deligne coordinate ring. -/
theorem delignePointMatrix_conjugate_eq
    (x : DeligneTorus.affineGroup.Points B)
    (g k : Matrix.GeneralLinearGroup (Fin 2) B)
    (he : (g : Matrix (Fin 2) (Fin 2) B) *
      (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ B) *
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) =
      (k : Matrix (Fin 2) (Fin 2) B) *
      (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ B) *
        (k⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B)) :
    g * delignePointMatrix x * g⁻¹ = k * delignePointMatrix x * k⁻¹ := by
  apply Units.ext
  change (g : Matrix (Fin 2) (Fin 2) B) * (delignePointMatrix x : Matrix (Fin 2) (Fin 2) B) *
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) =
    (k : Matrix (Fin 2) (Fin 2) B) * (delignePointMatrix x : Matrix (Fin 2) (Fin 2) B) *
      (k⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B)
  conv_lhs => rw [delignePointMatrix_linear_shape]
  conv_rhs => rw [delignePointMatrix_linear_shape]
  simp only [mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv, he]

#print axioms delignePointMatrix_linear_shape
#print axioms delignePointMatrix_conjugate_eq
end VasiuICM
