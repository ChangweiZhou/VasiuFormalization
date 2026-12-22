import RequestProject.Vasiu.AwayAdelicLocalIntegralMatrix
import RequestProject.Vasiu.TwoByTwoValuationDiagonalization

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual local evaluation of the original ambient adelic GL2 matrix
admits integral left/right diagonalization at EVERY original away place.
The diagonal entries are nonzero and their ratio lies in the local integer
ring; no rational prime-power/global normalization is claimed. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicLocalMatrix_diagonalization (v : RationalAwayFromPPlaces p) :
    ∃ (L U : Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ))
      (x : v.1.adicCompletion ℚ) (t : v.1.adicCompletionIntegers ℚ),
      x ≠ 0 ∧ t ≠ 0 ∧
      (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype L).val *
        (awayAdelicLocalMatrix p hp g v).val *
        (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype U).val =
      Matrix.diagonal ![x, (t : v.1.adicCompletion ℚ)*x] :=
  valuationGL_integral_diagonalization (v.1.adicCompletionIntegers ℚ)
    (awayAdelicLocalMatrix p hp g v)

end VasiuICM
#print axioms VasiuICM.awayAdelicLocalMatrix_diagonalization
