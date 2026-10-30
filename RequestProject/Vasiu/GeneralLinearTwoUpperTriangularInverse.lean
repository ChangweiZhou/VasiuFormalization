import RequestProject.Vasiu.DrinfeldMatrixPairIndex

/-! First-column preservation for an actual invertible two-by-two matrix.
The inverse conclusion uses the two entries of A⁻¹A=1, over any commutative
ring; no field or determinant-unit hypothesis is supplied separately. -/
noncomputable section
namespace VasiuICM.DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

theorem inverse_lowerLeft_eq_zero
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A.val 1 0 = 0) :
    A.inv 1 0 = 0 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) A.inv_val
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) A.inv_val
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, mul_zero, add_zero,
    Matrix.one_apply, ite_true] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, mul_zero, add_zero,
    Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h10
  calc
    A.inv 1 0 = A.inv 1 0 * (A.inv 0 0 * A.val 0 0) := by rw [h00, mul_one]
    _ = (A.inv 1 0 * A.val 0 0) * A.inv 0 0 := by ring
    _ = 0 := by rw [h10, zero_mul]

end VasiuICM.DrinfeldMatrixIndex
#print axioms VasiuICM.DrinfeldMatrixIndex.inverse_lowerLeft_eq_zero
