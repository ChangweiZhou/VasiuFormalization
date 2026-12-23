import RequestProject.Vasiu.AwayAdelicLocalRationalDiagonal
import RequestProject.Vasiu.AwayIntegralMatrixLocalAssembly

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual prime-to-p rational scalar/degree normalization in the original
ambient away-adelic matrix group. No action or decomposition independence
is asserted by this factorization theorem. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicMatrix_rational_diagonal_factorization :
    ∃ a b d : ℕ, 0<a ∧ 0<b ∧ 0<d ∧
      Nat.Coprime a p ∧ Nat.Coprime b p ∧ Nat.Coprime d p ∧
      ∃ L U : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp),
        L.val.val * g.val * U.val.val =
          Matrix.diagonal ![algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ)),
            (d : RationalAwayFromPAdeleRing p hp) *
              algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ))] := by
  obtain ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,L,U,hlocal⟩ :=
    awayAdelicMatrix_local_rational_diagonal p hp g
  let LL := awayIntegralMatrixLocalAssembly p hp L
  let UU := awayIntegralMatrixLocalAssembly p hp U
  refine ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,LL,UU,?_⟩
  have heval (v : RationalAwayFromPPlaces p) :
      (awayAdelicLocalMatrix p hp (LL.val*g*UU.val) v).val =
        Matrix.diagonal ![(a : v.1.adicCompletion ℚ)/(b : v.1.adicCompletion ℚ),
          (d : v.1.adicCompletion ℚ)*((a : v.1.adicCompletion ℚ)/(b : v.1.adicCompletion ℚ))] := by
    change (Matrix.GeneralLinearGroup.map _ (LL.val*g*UU.val)).val = _
    rw [map_mul,map_mul]
    change (awayAdelicLocalMatrix p hp LL.val v).val *
      (awayAdelicLocalMatrix p hp g v).val * (awayAdelicLocalMatrix p hp UU.val v).val = _
    rw [show LL=awayIntegralMatrixLocalAssembly p hp L from rfl,
      show UU=awayIntegralMatrixLocalAssembly p hp U from rfl,
      awayIntegralMatrixLocalAssembly_evaluate, awayIntegralMatrixLocalAssembly_evaluate]
    exact hlocal v
  ext i j v : 2
  have hv := congrArg (fun M => M i j) (heval v)
  have hscalar : (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ))) v =
      (a : v.1.adicCompletion ℚ)/(b : v.1.adicCompletion ℚ) := by
    change algebraMap ℚ (v.1.adicCompletion ℚ) ((a:ℚ)/(b:ℚ)) = _
    simp
  fin_cases i <;> fin_cases j
  · change _ = algebraMap ℚ (v.1.adicCompletion ℚ) ((a:ℚ)/(b:ℚ))
    simpa only [map_div₀,map_natCast,Matrix.diagonal_apply_eq,Matrix.cons_val_zero] using! hv
  · exact hv
  · exact hv
  · change _ = (d : v.1.adicCompletion ℚ)*algebraMap ℚ (v.1.adicCompletion ℚ) ((a:ℚ)/(b:ℚ))
    simpa only [map_div₀,map_natCast,Matrix.diagonal_apply_eq,Matrix.cons_val_one,Matrix.cons_val_zero] using! hv

end VasiuICM
#print axioms VasiuICM.awayAdelicMatrix_rational_diagonal_factorization
