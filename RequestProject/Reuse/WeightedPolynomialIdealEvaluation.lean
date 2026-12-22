import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (A : Type*) [CommRing A] (ι : Type*)

theorem weightedPolynomial_eval_mem_ideal_pow (J : Ideal A) (wt : ι → ℕ)
    (v : ι → A) (hv : ∀ i, v i ∈ J^(wt i))
    (f : MvPolynomial ι ℤ) (n : ℕ) (hf : IsWeightedHomogeneous wt f n) :
    eval₂ (Int.castRingHom A) v f ∈ J^n := by
  classical
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simpa using! (J^n).zero_mem
  | add f g hf hg ihf ihg => simpa using! (J^n).add_mem ihf ihg
  | monomial d r hd =>
    rw [eval₂_monomial]
    apply Ideal.mul_mem_left
    have hprod (s : Finset ι) :
        ∏ i ∈ s, v i ^ d i ∈ J^(∑ i ∈ s, d i * wt i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
        apply Ideal.mul_mem_mul
        · have hh := Ideal.pow_mem_pow (hv i) (d i)
          simpa only [← pow_mul, Nat.mul_comm] using! hh
        · exact ih
    have hw : (∑ i ∈ d.support, d i * wt i) = n := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id] using! hd
    simpa only [Finsupp.prod, hw] using! hprod d.support

end VasiuICM
