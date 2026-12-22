import RequestProject.Vasiu.AwayAdelicLocalDiagonalization

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Choose actual local integral diagonalizing factors, taking the
inverse local integral matrix at good places. The diagonal is literally
one outside a finite set, preparing genuine restricted-product patching. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicLocalMatrix_diagonalization_good (v : RationalAwayFromPPlaces p) :
    ∃ (L U : Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ))
      (x : v.1.adicCompletion ℚ) (t : v.1.adicCompletionIntegers ℚ),
      x ≠ 0 ∧ t ≠ 0 ∧
      (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype L).val *
        (awayAdelicLocalMatrix p hp g v).val *
        (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype U).val =
      Matrix.diagonal ![x, (t : v.1.adicCompletion ℚ)*x] ∧
      (((∀ a b : Fin 2, (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ) ∧
        (∀ a b : Fin 2, ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ)) → x=1 ∧ t=1) := by
  classical
  by_cases hgood : (∀ a b : Fin 2, (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ) ∧
      (∀ a b : Fin 2, ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ)
  · obtain ⟨G,hG⟩ := awayAdelicLocalMatrix_integralLift p hp g v hgood.1 hgood.2
    refine ⟨G⁻¹,1,1,1,one_ne_zero,one_ne_zero,?_,fun _ => ⟨rfl,rfl⟩⟩
    rw [map_inv,hG,map_one]
    simp only [Units.val_inv_eq_inv_val, Units.val_one, Units.inv_mul, mul_one,
      OneMemClass.coe_one, one_mul]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · obtain ⟨L,U,x,t,hx,ht,heq⟩ := awayAdelicLocalMatrix_diagonalization p hp g v
    exact ⟨L,U,x,t,hx,ht,heq,fun h => (hgood h).elim⟩

theorem awayAdelicMatrix_exists_finiteDiagonalData :
    ∃ (L U : ∀ v : RationalAwayFromPPlaces p,
        Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ))
      (x : ∀ v : RationalAwayFromPPlaces p, v.1.adicCompletion ℚ)
      (t : ∀ v : RationalAwayFromPPlaces p, v.1.adicCompletionIntegers ℚ),
      (∀ v, x v ≠ 0 ∧ t v ≠ 0 ∧
        (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype (L v)).val *
          (awayAdelicLocalMatrix p hp g v).val *
          (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype (U v)).val =
        Matrix.diagonal ![x v, (t v : v.1.adicCompletion ℚ)*x v]) ∧
      ∀ᶠ v in Filter.cofinite, x v=1 ∧ t v=1 := by
  classical
  choose L U x t hx ht heq hgood using awayAdelicLocalMatrix_diagonalization_good p hp g
  refine ⟨L,U,x,t,fun v => ⟨hx v,ht v,heq v⟩,?_⟩
  filter_upwards [awayAdelicMatrix_eventually_integral_inverse p hp g] with v hv
  exact hgood v hv

end VasiuICM
#print axioms VasiuICM.awayAdelicLocalMatrix_diagonalization_good
#print axioms VasiuICM.awayAdelicMatrix_exists_finiteDiagonalData
