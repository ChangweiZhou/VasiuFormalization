import RequestProject.Vasiu.TwoByTwoIntegralPivotElimination
import Mathlib.Data.Finset.Max

/-! Select and move an actual valuation-maximal entry using integral
permutation units, so the local elimination premise is produced. -/
noncomputable section
namespace VasiuICM

def matrixTwoSwapUnit (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def matrixTwoPivotSwap (R : Type*) [CommRing R] (i : Fin 2) :
    Matrix.GeneralLinearGroup (Fin 2) R := if i=0 then 1 else matrixTwoSwapUnit R

theorem valuationMatrix_exists_maximal_zeroPivot {K : Type*} [Field K]
    (A : ValuationSubring K) (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) A,
      ∀ a b, A.valuation (((Matrix.GeneralLinearGroup.map A.subtype P).val * M *
        (Matrix.GeneralLinearGroup.map A.subtype Q).val) a b) ≤
      A.valuation (((Matrix.GeneralLinearGroup.map A.subtype P).val * M *
        (Matrix.GeneralLinearGroup.map A.subtype Q).val) 0 0) := by
  obtain ⟨ij, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin 2 × Fin 2 => A.valuation (M ij.1 ij.2)) Finset.univ_nonempty
  have hm : ∀ a b, A.valuation (M a b) ≤ A.valuation (M ij.1 ij.2) :=
    fun a b => hmax (a,b) (Finset.mem_univ _)
  refine ⟨matrixTwoPivotSwap A ij.1, matrixTwoPivotSwap A ij.2, ?_⟩
  intro a b
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [matrixTwoPivotSwap, matrixTwoSwapUnit, Matrix.GeneralLinearGroup.map,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | exact hm 0 0 | exact hm 0 1 | exact hm 1 0 | exact hm 1 1

end VasiuICM
#print axioms VasiuICM.valuationMatrix_exists_maximal_zeroPivot
