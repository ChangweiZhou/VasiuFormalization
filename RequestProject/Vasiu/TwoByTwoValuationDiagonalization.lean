import RequestProject.Vasiu.TwoByTwoValuationPivotSelection

/-! Produced integral left/right diagonalization over any valuation
subring of a field, including the divisibility of the second diagonal by
the first. No chosen-pivot or factorization hypothesis remains. -/
noncomputable section
namespace VasiuICM

theorem valuationMatrix_integral_diagonalization {K : Type*} [Field K]
    (A : ValuationSubring K) (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ (L U : Matrix.GeneralLinearGroup (Fin 2) A) (x : K) (t : A),
      (Matrix.GeneralLinearGroup.map A.subtype L).val * M *
        (Matrix.GeneralLinearGroup.map A.subtype U).val =
      Matrix.diagonal ![x, (t : K)*x] := by
  obtain ⟨P,Q,hmax⟩ := valuationMatrix_exists_maximal_zeroPivot A M
  let M' := (Matrix.GeneralLinearGroup.map A.subtype P).val * M *
    (Matrix.GeneralLinearGroup.map A.subtype Q).val
  obtain ⟨L,U,u,v,heq⟩ := valuationPivot_integral_elimination A M' hmax
  obtain ⟨w,hw⟩ := (A.valuation_le_iff (M' 1 1) (M' 0 0)).mp (hmax 1 1)
  obtain ⟨z,hz⟩ := (A.valuation_le_iff (M' 0 1) (M' 0 0)).mp (hmax 0 1)
  refine ⟨L*P,Q*U,M' 0 0,w-u*z,?_⟩
  have hentry : M' 1 1 - (u : K)*M' 0 1 = ((w-u*z : A) : K)*M' 0 0 := by
    push_cast
    rw [← hw, ← hz]
    ring
  rw [hentry] at heq
  simpa only [map_mul, Units.val_mul, M', mul_assoc] using! heq

theorem valuationGL_integral_diagonalization {K : Type*} [Field K]
    (A : ValuationSubring K) (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    ∃ (L U : Matrix.GeneralLinearGroup (Fin 2) A) (x : K) (t : A),
      x ≠ 0 ∧ t ≠ 0 ∧
      (Matrix.GeneralLinearGroup.map A.subtype L).val * g.val *
        (Matrix.GeneralLinearGroup.map A.subtype U).val =
      Matrix.diagonal ![x, (t : K)*x] := by
  obtain ⟨L,U,x,t,heq⟩ := valuationMatrix_integral_diagonalization A g.val
  have hd := (Matrix.GeneralLinearGroup.map A.subtype L * g *
    Matrix.GeneralLinearGroup.map A.subtype U).det_ne_zero
  change ((Matrix.GeneralLinearGroup.map A.subtype L).val * g.val *
    (Matrix.GeneralLinearGroup.map A.subtype U).val).det ≠ 0 at hd
  rw [heq, Matrix.det_fin_two] at hd
  simp only [Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_zero, sub_zero] at hd
  refine ⟨L,U,x,t,?_,?_,heq⟩
  · intro hx
    apply hd
    simp [hx]
  · intro ht
    apply hd
    simp [ht]

end VasiuICM
#print axioms VasiuICM.valuationMatrix_integral_diagonalization
#print axioms VasiuICM.valuationGL_integral_diagonalization
