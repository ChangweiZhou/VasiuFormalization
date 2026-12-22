import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation

/-! Scalar maps preserve and injective maps reflect the genuine two-sided
weighted relation. None of the four natural degrees is cancelled. -/
noncomputable section
namespace VasiuICM

theorem weightedDiagonalTwo_double_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e d : ℕ) (F : Matrix (Fin 2) (Fin 2) R) :
    (weightedDiagonalTwo e * F * weightedDiagonalTwo d).map f =
      weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem weightedDiagonalTwo_double_relation_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e d e' d' : ℕ) (F F' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo e * F * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * F' * weightedDiagonalTwo d') :
    weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * F'.map f * weightedDiagonalTwo d' := by
  ext i j
  have hh := congrArg f (congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) h)
  fin_cases i <;> fin_cases j <;>
    simpa [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal] using! hh

theorem weightedDiagonalTwo_double_relation_of_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (e d e' d' : ℕ)
    (F F' : Matrix (Fin 2) (Fin 2) R)
    (h : weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * F'.map f * weightedDiagonalTwo d') :
    weightedDiagonalTwo e * F * weightedDiagonalTwo d =
      weightedDiagonalTwo e' * F' * weightedDiagonalTwo d' := by
  ext i j
  apply hf
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) h
  fin_cases i <;> fin_cases j <;>
    simpa [weightedDiagonalTwo, Matrix.diagonal_mul, Matrix.mul_diagonal] using! hh

end VasiuICM
#print axioms VasiuICM.weightedDiagonalTwo_double_relation_map
#print axioms VasiuICM.weightedDiagonalTwo_double_relation_of_map

#print axioms VasiuICM.weightedDiagonalTwo_double_map
