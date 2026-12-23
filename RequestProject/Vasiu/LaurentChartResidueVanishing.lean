import Mathlib.Algebra.Polynomial.Laurent

/-! Exact coefficient(-1) identities for the two ACTUAL differential chart
images: p(x) and −x⁻² p(x⁻¹). Geometric attachment is separate. -/
noncomputable section
namespace VasiuICM
variable {K : Type*} [CommRing K]

-- Mathlib v4.34: Laurent polynomials are their own structure; coefficients are read through
-- `LaurentPolynomial.coeff` (written `.coeff n`) instead of applying the polynomial to `n`.
lemma polynomial_toLaurent_negative_coefficient (p : Polynomial K) (n : ℤ) (hn : n < 0) :
    (Polynomial.toLaurent p).coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨m, hm⟩
  exact (not_lt_of_ge (hm ▸ Int.natCast_nonneg m)) hn

lemma polynomial_toLaurent_residue_zero (p : Polynomial K) :
    (Polynomial.toLaurent p).coeff (-1) = 0 :=
  polynomial_toLaurent_negative_coefficient p (-1) (by decide)

lemma infinity_polynomial_differential_residue_zero (p : Polynomial K) :
    ((-LaurentPolynomial.T (-2) : LaurentPolynomial K) *
      LaurentPolynomial.invert (Polynomial.toLaurent p)).coeff (-1) = 0 := by
  have hc : ((LaurentPolynomial.T (-2) : LaurentPolynomial K) *
      LaurentPolynomial.invert (Polynomial.toLaurent p)).coeff (-1) =
      (LaurentPolynomial.invert (Polynomial.toLaurent p)).coeff (1 : ℤ) := by
    simpa only [LaurentPolynomial.T, neg_neg, Int.reduceAdd, one_mul] using!
      (AddMonoidAlgebra.coeff_single_mul_apply
        (LaurentPolynomial.invert (Polynomial.toLaurent p)) (1 : K) (-2 : ℤ) (-1 : ℤ))
  rw [neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hc, LaurentPolynomial.invert_apply]
  rw [polynomial_toLaurent_residue_zero, neg_zero]

end VasiuICM
#print axioms VasiuICM.infinity_polynomial_differential_residue_zero
