import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
universe u v w
namespace VasiuICM

/-- Homogeneous evaluation under the actual common coordinate rescaling.
This is the algebraic input for comparing projective chart maps; it does not
assert equality of scheme morphisms. No invertibility is needed here. -/
theorem homogeneous_eval_rescale
    {σ : Type u} {R : Type v} {C : Type w} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (c : C)
    (p : MvPolynomial σ R) (n : ℕ) (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂Hom ρ (fun i => c * a i) p =
      c^n * MvPolynomial.eval₂Hom ρ a p := by
  classical
  change p.eval₂ ρ (fun i => c * a i) = c^n * p.eval₂ ρ a
  rw [MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.degree = n := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hd) (hp.coeff_eq_zero h)
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change ρ (p.coeff d) * (c^d.degree * ∏ i ∈ d.support, a i ^ d i) = _
  rw [hdeg]
  ac_rfl

end VasiuICM
#print axioms VasiuICM.homogeneous_eval_rescale
