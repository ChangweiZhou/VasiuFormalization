import RequestProject.Reuse.WeightedPolynomialIdealEvaluation

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (A : Type*) [CommRing A] (ι : Type*)

theorem polynomial_supported_eval_mem_ideal_pow (J : Ideal A) (v : ι → ℕ)
    (x : ι → A) (hx : ∀ i, x i ∈ J^(v i))
    (f : MvPolynomial ι ℤ) (N : ℕ)
    (hf : ∀ d ∈ f.support, N ≤ Finsupp.weight v d) :
    eval₂ (Int.castRingHom A) x f ∈ J^N := by
  classical
  rw [f.as_sum]
  rw [eval₂_sum]
  apply (J^N).sum_mem
  intro d hd
  rw [eval₂_monomial]
  apply Ideal.mul_mem_left
  have hprod (s : Finset ι) :
      ∏ i ∈ s, x i ^ d i ∈ J^(∑ i ∈ s, d i * v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      apply Ideal.mul_mem_mul
      · have hh := Ideal.pow_mem_pow (hx i) (d i)
        simpa only [← pow_mul, Nat.mul_comm] using! hh
      · exact ih
  have he : N ≤ ∑ i ∈ d.support, d i*v i := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id] using! hf d hd
  exact Ideal.pow_le_pow_right he (hprod d.support)

end VasiuICM
