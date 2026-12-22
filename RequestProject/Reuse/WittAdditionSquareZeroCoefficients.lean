import RequestProject.Reuse.PolynomialSquareZeroEvaluation
import RequestProject.Reuse.WittAdditionDerivativeAtZero

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]

theorem wittAddition_squareZero_coeff (A : Type*) [CommRing A]
    (J : Ideal A) (hJ : J^2 = ⊥) (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ J) (hy : ∀ i, y.coeff i ∈ J) (n : ℕ) :
    (x+y).coeff n = x.coeff n + y.coeff n := by
  let f : MvPolynomial (Fin 2 × ℕ) ℤ :=
    WittVector.wittAdd p n - (X (0,n) + X (1,n))
  have h0 : constantCoeff f = 0 := by
    simp [f,wittAddition_constantCoeff_zero]
  have h1 (v : Fin 2 × ℕ) : constantCoeff (pderiv v f) = 0 := by
    dsimp [f]
    rw [map_sub,map_sub,wittAddition_derivative_at_zero,sub_self]
  have hv (i : Fin 2 × ℕ) : Function.uncurry ![x.coeff,y.coeff] i ∈ J := by
    rcases i with ⟨i,j⟩
    fin_cases i
    · simpa using! hx j
    · simpa using! hy j
  have h := polynomial_squareZero_evaluation A (Fin 2 × ℕ) J hJ
    (Function.uncurry ![x.coeff,y.coeff]) hv f h0 h1
  rw [WittVector.add_coeff]
  apply sub_eq_zero.mp
  simpa [f,WittVector.peval,aeval_def,algebraMap_int_eq,eval₂_sub,eval₂_add,eval₂_X] using! h
end VasiuICM
