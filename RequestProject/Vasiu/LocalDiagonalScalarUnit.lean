import RequestProject.Vasiu.TwoDiagonalUnitNormalization

noncomputable section
namespace VasiuICM

theorem diagonalTwo_integral_scalar_divisibility {K : Type*} [Field K]
    (A : Subring K) (L U : Matrix.GeneralLinearGroup (Fin 2) A)
    (r s : K) (d e : A)
    (h : Matrix.diagonal ![r,(d:K)*r] =
      (Matrix.GeneralLinearGroup.map A.subtype L).val *
        Matrix.diagonal ![s,(e:K)*s] * (Matrix.GeneralLinearGroup.map A.subtype U).val) :
    ∃ c : A, r = (c:K)*s := by
  refine ⟨L.val 0 0 * U.val 0 0 + e * L.val 0 1 * U.val 1 0,?_⟩
  have hh := congrArg (fun M => M 0 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.GeneralLinearGroup.map_apply] at hh
  rw [hh]
  push_cast
  ring

theorem diagonalTwo_integral_scalar_unit {K : Type*} [Field K]
    (A : Subring K) (L U : Matrix.GeneralLinearGroup (Fin 2) A)
    (r s : K) (hs : s≠0) (d e : A)
    (h : Matrix.diagonal ![r,(d:K)*r] =
      (Matrix.GeneralLinearGroup.map A.subtype L).val *
        Matrix.diagonal ![s,(e:K)*s] * (Matrix.GeneralLinearGroup.map A.subtype U).val) :
    ∃ c : Aˣ, r = ((c:A):K)*s := by
  obtain ⟨c,hc⟩ := diagonalTwo_integral_scalar_divisibility A L U r s d e h
  have hi : Matrix.diagonal ![s,(e:K)*s] =
      (Matrix.GeneralLinearGroup.map A.subtype L⁻¹).val *
        Matrix.diagonal ![r,(d:K)*r] * (Matrix.GeneralLinearGroup.map A.subtype U⁻¹).val := by
    rw [h,map_inv,map_inv]
    simp only [Units.val_inv_eq_inv_val,← mul_assoc,Units.inv_mul,one_mul]
    simp only [mul_assoc,Units.mul_inv,mul_one]
  obtain ⟨c',hc'⟩ := diagonalTwo_integral_scalar_divisibility A L⁻¹ U⁻¹ s r e d hi
  have hcc' : c'*c=1 := by
    apply Subtype.ext
    change (c':K)*(c:K)=1
    apply mul_right_cancel₀ hs
    calc
      _ = (c':K)*((c:K)*s) := mul_assoc _ _ _
      _ = s := by rw [← hc,← hc']
      _ = 1*s := (one_mul s).symm
  refine ⟨⟨c,c',?_,hcc'⟩,hc⟩
  simpa only [mul_comm] using! hcc'

end VasiuICM
#print axioms VasiuICM.diagonalTwo_integral_scalar_unit
