import RequestProject.Vasiu.StandardModularGL2AwayFromPLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! An ACTUAL ambient away-adelic matrix and its inverse are integral
simultaneously outside finitely many original places. This does not assert
integral invertibility at the exceptional places or a global factorization. -/
noncomputable section
open scoped RestrictedProduct
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicMatrix_eventually_integral_inverse :
    ∀ᶠ v : RationalAwayFromPPlaces p in Filter.cofinite,
      (∀ a b : Fin 2, (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ) ∧
      (∀ a b : Fin 2, ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ) := by
  have hval : ∀ a b : Fin 2, ∀ᶠ v : RationalAwayFromPPlaces p in Filter.cofinite,
      (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ :=
    fun a b => RestrictedProduct.eventually _ _ (g.val a b)
  have hinv : ∀ a b : Fin 2, ∀ᶠ v : RationalAwayFromPPlaces p in Filter.cofinite,
      ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ :=
    fun a b => RestrictedProduct.eventually _ _ ((g⁻¹).val a b)
  exact (Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hval a))).and
    (Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hinv a)))

theorem awayAdelicMatrix_finite_badPlaces :
    {v : RationalAwayFromPPlaces p |
      ¬ ((∀ a b : Fin 2, (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ) ∧
         (∀ a b : Fin 2, ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ))}.Finite :=
  Filter.eventually_cofinite.mp (awayAdelicMatrix_eventually_integral_inverse p hp g)

end VasiuICM
#print axioms VasiuICM.awayAdelicMatrix_eventually_integral_inverse
#print axioms VasiuICM.awayAdelicMatrix_finite_badPlaces
