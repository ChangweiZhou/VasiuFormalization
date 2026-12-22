import RequestProject.Vasiu.WeightedMatrixTwoKernelPreimage

noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

theorem weightedMatrixTwo_second_preimage (e d s : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    pairMap (weightedMatrixTwo e d s A.val) ((d : R)*A.inv 0 1,A.inv 1 1) =
      (0,(s : R)*(e : R)*(d : R)) := by
  have h0 : A.val 0 0*A.inv 0 1 + A.val 0 1*A.inv 1 1 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) A.val_inv
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using! hh
  have h1 : A.val 1 0*A.inv 0 1 + A.val 1 1*A.inv 1 1 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) A.val_inv
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using! hh
  rw [weightedMatrixTwo_pairMap]
  apply Prod.ext
  · change (s : R)*(A.val 0 0*((d : R)*A.inv 0 1)+(d : R)*A.val 0 1*A.inv 1 1) = _
    calc
      _ = (s : R)*(d : R)*(A.val 0 0*A.inv 0 1+A.val 0 1*A.inv 1 1) := by ring
      _ = _ := by rw [h0,mul_zero]
  · change (s : R)*(e : R)*(A.val 1 0*((d : R)*A.inv 0 1)+(d : R)*A.val 1 1*A.inv 1 1) = (s : R)*(e : R)*(d : R)
    calc
      _ = (s : R)*(e : R)*(d : R)*(A.val 1 0*A.inv 0 1+A.val 1 1*A.inv 1 1) := by ring
      _ = _ := by rw [h1,mul_one]

end VasiuICM
#print axioms VasiuICM.weightedMatrixTwo_second_preimage
