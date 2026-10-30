import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Integral elementary elimination at a produced valuation-maximal pivot.
This is local Gaussian elimination, not a global adelic factorization. -/
noncomputable section
namespace VasiuICM

def matrixTransvectionUnit {R : Type*} [CommRing R] (i j : Fin 2) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by simp [Matrix.transvection_mul_transvection_same, hij]
  inv_val := by simp [Matrix.transvection_mul_transvection_same, hij]

theorem twoByTwo_pivot_elimination {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) K) (u v : K)
    (hc : M 1 0 = u * M 0 0) (hb : M 0 1 = v * M 0 0) :
    Matrix.transvection (1 : Fin 2) 0 (-u) * M * Matrix.transvection (0 : Fin 2) 1 (-v) =
      Matrix.diagonal ![M 0 0, M 1 1 - u * M 0 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.single, hc, hb] <;> ring

theorem valuationPivot_integral_elimination {K : Type*} [Field K]
    (A : ValuationSubring K) (M : Matrix (Fin 2) (Fin 2) K)
    (hmax : ∀ a b, A.valuation (M a b) ≤ A.valuation (M 0 0)) :
    ∃ (L U : Matrix.GeneralLinearGroup (Fin 2) A) (u v : A),
      (Matrix.GeneralLinearGroup.map A.subtype L).val * M *
        (Matrix.GeneralLinearGroup.map A.subtype U).val =
      Matrix.diagonal ![M 0 0, M 1 1 - (u : K) * M 0 1] := by
  obtain ⟨u, hu⟩ := (A.valuation_le_iff (M 1 0) (M 0 0)).mp (hmax 1 0)
  obtain ⟨v, hv⟩ := (A.valuation_le_iff (M 0 1) (M 0 0)).mp (hmax 0 1)
  refine ⟨matrixTransvectionUnit 1 0 (by decide) (-u),
    matrixTransvectionUnit 0 1 (by decide) (-v), u, v, ?_⟩
  change (Matrix.transvection (1 : Fin 2) 0 (-u)).map A.subtype * M *
    (Matrix.transvection (0 : Fin 2) 1 (-v)).map A.subtype = _
  have hL : (Matrix.transvection (1 : Fin 2) 0 (-u)).map A.subtype =
      Matrix.transvection (1 : Fin 2) 0 (-(u : K)) := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.transvection, Matrix.single]
  have hU : (Matrix.transvection (0 : Fin 2) 1 (-v)).map A.subtype =
      Matrix.transvection (0 : Fin 2) 1 (-(v : K)) := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.transvection, Matrix.single]
  rw [hL,hU]
  exact twoByTwo_pivot_elimination M (u : K) (v : K) hu.symm hv.symm

end VasiuICM
#print axioms VasiuICM.twoByTwo_pivot_elimination
#print axioms VasiuICM.valuationPivot_integral_elimination
