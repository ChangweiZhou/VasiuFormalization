import RequestProject.Reuse.WittMultiplicationRemainderSupport
import RequestProject.Reuse.PolynomialSupportedIdealEvaluation

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]

theorem wittMultiplication_remainder_squareZero (A : Type*) [CommRing A]
    (J : Ideal A) (hJ : J^2 = ⊥) (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ J) (n : ℕ) :
    WittVector.peval (WittVector.polyOfInterest p n) ![x.coeff,y.coeff] = 0 := by
  classical
  have hv (j : Fin 2 × ℕ) : Function.uncurry ![x.coeff,y.coeff] j ∈
      J^(if j.1=0 then 1 else 0) := by
    rcases j with ⟨j,i⟩
    fin_cases j
    · simpa using! hx i
    · simp
  have h := polynomial_supported_eval_mem_ideal_pow A (Fin 2 × ℕ) J
    (fun j => if j.1=0 then 1 else 0) (Function.uncurry ![x.coeff,y.coeff]) hv
    (WittVector.polyOfInterest p n) 2 (wittMultiplication_remainder_support p n)
  rw [hJ,Ideal.mem_bot] at h
  simpa only [WittVector.peval,aeval_def,algebraMap_int_eq] using! h
end VasiuICM
