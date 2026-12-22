import RequestProject.Reuse.PolynomialDerivativeAtZeroCoefficient
import RequestProject.Reuse.PolynomialSupportedIdealEvaluation

noncomputable section
namespace VasiuICM
open MvPolynomial

theorem polynomial_squareZero_evaluation (A : Type*) [CommRing A] (ι : Type*)
    (J : Ideal A) (hJ : J^2 = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ J)
    (f : MvPolynomial ι ℤ) (h0 : constantCoeff f = 0)
    (h1 : ∀ i, constantCoeff (pderiv i f) = 0) :
    eval₂ (Int.castRingHom A) x f = 0 := by
  classical
  have hs (d : ι →₀ ℕ) (hd : d ∈ f.support) : 2 ≤ d.degree := by
    have hc : coeff d f ≠ 0 := mem_support_iff.mp hd
    by_contra h
    have hl : d.degree < 2 := Nat.lt_of_not_ge h
    have hcases : d.degree = 0 ∨ d.degree = 1 := by omega
    rcases hcases with hz | ho
    · have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hz
      subst d
      exact hc h0
    · have hr : d ∈ Set.range (fun i : ι => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]
        exact ho
      obtain ⟨i, rfl⟩ := hr
      exact hc ((polynomialDerivativeAtZero_coefficient ℤ ι i f).symm.trans (h1 i))
  have hm := polynomial_supported_eval_mem_ideal_pow A ι J (fun _ => 1) x
    (fun i => by simpa using! hx i) f 2 (fun d hd => by
      simpa only [← Finsupp.degree_eq_weight_one] using! hs d hd)
  rw [hJ,Ideal.mem_bot] at hm
  exact hm
end VasiuICM
