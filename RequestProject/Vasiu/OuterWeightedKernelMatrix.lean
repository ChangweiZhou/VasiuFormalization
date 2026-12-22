import RequestProject.Vasiu.WeightedMatrixTwoKernelPreimage
import RequestProject.Vasiu.DoubleWeightedMatrixRelation

namespace VasiuICM

theorem outerWeightedKernelMatrix_eq {R : Type*} [CommRing R]
    (b e d n : ℕ) (P F Q : Matrix (Fin 2) (Fin 2) R) :
    P * weightedMatrixTwo e d (b*n) F * Q =
      (n:R) • ((b:R) • (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q)) := by
  simp only [weightedMatrixTwo,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Nat.cast_mul,
    Matrix.mul_assoc,mul_comm (b:R) (n:R)]

theorem outerWeightedKernelMatrix_map_of_total {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b e d b' e' d' n : ℕ)
    (P F Q : Matrix (Fin 2) (Fin 2) R) (P' F' Q' : Matrix (Fin 2) (Fin 2) S)
    (h : ((b:R) • (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q)).map f =
      (b':S) • (P'*weightedDiagonalTwo e'*F'*weightedDiagonalTwo d'*Q')) :
    (P*weightedMatrixTwo e d (b*n) F*Q).map f =
      P'*weightedMatrixTwo e' d' (b'*n) F'*Q' := by
  rw [outerWeightedKernelMatrix_eq,outerWeightedKernelMatrix_eq]
  ext i j
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) S => (n:S)*A i j) h
  simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast] using! hh

end VasiuICM
#print axioms VasiuICM.outerWeightedKernelMatrix_eq
#print axioms VasiuICM.outerWeightedKernelMatrix_map_of_total
