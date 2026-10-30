import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation

/-! The SAME diagonal relation is preserved by simultaneous inversion;
no inverse for the diagonal matrix is assumed. -/
noncomputable section
namespace VasiuICM

theorem weightedDiagonalTwo_relation_inv
    {R : Type*} [CommRing R] (d : ℕ)
    (H H' : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : weightedDiagonalTwo d * H'.val = H.val * weightedDiagonalTwo d) :
    weightedDiagonalTwo d * (H'⁻¹).val = (H⁻¹).val * weightedDiagonalTwo d := by
  have hh := congrArg (fun X : Matrix (Fin 2) (Fin 2) R =>
    (H⁻¹).val * X * (H'⁻¹).val) h
  simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv,
    one_mul, mul_one] using hh.symm

end VasiuICM
#print axioms VasiuICM.weightedDiagonalTwo_relation_inv
