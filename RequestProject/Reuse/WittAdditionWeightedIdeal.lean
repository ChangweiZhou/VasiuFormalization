import RequestProject.Reuse.WittAdditionWeightedHomogeneous
import RequestProject.Reuse.WeightedPolynomialIdealEvaluation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittAddition_coeff_mem_weighted_ideal (J : Ideal A)
    (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ J^(p^i)) (hy : ∀ i, y.coeff i ∈ J^(p^i)) (n : ℕ) :
    (x+y).coeff n ∈ J^(p^n) := by
  rw [WittVector.add_coeff]
  apply weightedPolynomial_eval_mem_ideal_pow A (Fin 2 × ℕ) J
    (fun j => p^j.2) (fun j => ![x.coeff, y.coeff] j.1 j.2)
  · intro j
    rcases j with ⟨j,i⟩
    fin_cases j
    · exact hx i
    · exact hy i
  · exact wittAddition_weightedHomogeneous p n

end VasiuICM
