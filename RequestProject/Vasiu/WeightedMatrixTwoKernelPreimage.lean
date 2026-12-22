import RequestProject.Vasiu.DrinfeldMatrixPairAddHom
import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation

/-! The full weighted matrix and its explicit preimage of the first kernel
generator. Crucially A is genuinely invertible in the FULL coefficient ring;
no natural representative lift is declared invertible. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

def weightedMatrixTwo (e d s : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  (s : R) • (weightedDiagonalTwo e * A * weightedDiagonalTwo d)

theorem weightedMatrixTwo_pairMap (e d s : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    pairMap (weightedMatrixTwo e d s A) (x,y) =
      ((s : R)*(A 0 0*x+(d : R)*A 0 1*y),
       (s : R)*(e : R)*(A 1 0*x+(d : R)*A 1 1*y)) := by
  ext <;> simp [pairMap,weightedMatrixTwo,weightedDiagonalTwo,Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem weightedMatrixTwo_first_preimage (e d s : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    pairMap (weightedMatrixTwo e d s A.val) ((d : R)*A.inv 0 0,A.inv 1 0) =
      ((s : R)*(d : R),0) := by
  have h0 : A.val 0 0*A.inv 0 0 + A.val 0 1*A.inv 1 0 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) A.val_inv
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using! hh
  have h1 : A.val 1 0*A.inv 0 0 + A.val 1 1*A.inv 1 0 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) A.val_inv
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using! hh
  rw [weightedMatrixTwo_pairMap]
  apply Prod.ext
  · change (s : R)*(A.val 0 0*((d : R)*A.inv 0 0)+(d : R)*A.val 0 1*A.inv 1 0) = _
    calc
      _ = (s : R)*(d : R)*(A.val 0 0*A.inv 0 0+A.val 0 1*A.inv 1 0) := by ring
      _ = _ := by rw [h0,mul_one]
  · change (s : R)*(e : R)*(A.val 1 0*((d : R)*A.inv 0 0)+(d : R)*A.val 1 1*A.inv 1 0) = 0
    calc
      _ = (s : R)*(e : R)*(d : R)*(A.val 1 0*A.inv 0 0+A.val 1 1*A.inv 1 0) := by ring
      _ = _ := by rw [h1,mul_zero]

end VasiuICM
#print axioms VasiuICM.weightedMatrixTwo_pairMap
#print axioms VasiuICM.weightedMatrixTwo_first_preimage
