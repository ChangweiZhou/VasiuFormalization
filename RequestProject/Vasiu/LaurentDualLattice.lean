import RequestProject.Vasiu.LaurentFiniteBandRepresentation

/-! The second polynomial dual lattice is derived by actual Laurent monomial
tests. The infinity differential change is EXACTLY −T² Gᵀ r. -/
noncomputable section
universe u v
open scoped BigOperators Matrix
namespace VasiuICM.LaurentDuality
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

 theorem residuePair_mulVec (r v : ι → LaurentPolynomial K)
    (G : Matrix ι ι (LaurentPolynomial K)) :
    residuePair r (G.mulVec v) = residuePair (G.transpose.mulVec r) v := by
  have h := Matrix.dotProduct_mulVec r G v
  rw [← Matrix.mulVec_transpose] at h
  let c : LaurentPolynomial K →+ K :=
    -- Mathlib v4.34: Laurent polynomials are a structure; read coefficients through `.coeff`.
    { toFun := fun f => f.coeff (-1)
      map_zero' := rfl
      map_add' := fun f g => laurent_coeff_add f g (-1) }
  have hc := congrArg c h
  simp only [dotProduct, map_sum] at hc
  exact hc


 theorem monomialVector_nonpositive (i : ι) (n : ℤ) (hn : n ≤ 0) :
    ∃ p : ι → Polynomial K, inversePolynomialVector p = monomialVector (K:=K) i n := by
  apply inversePolynomialVector_of_nonpositive
  intro j m hm
  by_cases hj : j = i
  · subst j
    simp only [monomialVector, Pi.single_eq_same, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne (by omega)
  · simp [monomialVector, Pi.single_eq_of_ne hj]

 theorem dualInfinity_coeff_vanish
    (G : Matrix ι ι (LaurentPolynomial K)) (r : ι → LaurentPolynomial K)
    (h : ∀ p : ι → Polynomial K,
      residuePair r (G.mulVec (inversePolynomialVector p)) = 0)
    (i : ι) (m : ℤ) (hm : -1 ≤ m) :
    ((G.transpose.mulVec r) i).coeff m = 0 := by
  obtain ⟨p,hp⟩ := monomialVector_nonpositive (K:=K) i (-1-m) (by omega)
  have hz := h p
  rw [hp, residuePair_mulVec, residuePair_monomial] at hz
  convert hz using 1 <;> congr 1 <;> omega

 theorem dualInfinity_is_inversePolynomial
    (G : Matrix ι ι (LaurentPolynomial K)) (r : ι → LaurentPolynomial K)
    (h : ∀ p : ι → Polynomial K,
      residuePair r (G.mulVec (inversePolynomialVector p)) = 0) :
    ∃ p : ι → Polynomial K,
      inversePolynomialVector p =
        fun i => -LaurentPolynomial.T (2 : ℤ) * (G.transpose.mulVec r) i := by
  apply inversePolynomialVector_of_nonpositive
  intro i m hm
  change (show LaurentPolynomial K from (-LaurentPolynomial.T (2 : ℤ)) * (G.transpose.mulVec r) i).coeff m = 0
  rw [neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  have hs : (show LaurentPolynomial K from LaurentPolynomial.T (2 : ℤ) * (G.transpose.mulVec r) i).coeff m =
      ((G.transpose.mulVec r) i).coeff (m-2) := by
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1 <;> omega
  rw [hs, dualInfinity_coeff_vanish G r h i (m-2) (by omega), neg_zero]

 theorem transition_annihilator_dualLattice
    (G H : Matrix ι ι (LaurentPolynomial K)) (hGH : G * H = 1)
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K)
    (hzero : ∀ p : ι → Polynomial K, ell (polynomialVector p) = 0)
    (hinfty : ∀ p : ι → Polynomial K, ell (G.mulVec (inversePolynomialVector p)) = 0) :
    ∃ p₀ pInf : ι → Polynomial K,
      residuePair (polynomialVector p₀) = ell ∧
      inversePolynomialVector pInf =
        fun i => -LaurentPolynomial.T (2 : ℤ) *
          (G.transpose.mulVec (polynomialVector p₀)) i := by
  obtain ⟨p₀,hp₀⟩ := transition_annihilator_residue_representative G H hGH ell hzero hinfty
  have h : ∀ p : ι → Polynomial K,
      residuePair (polynomialVector p₀) (G.mulVec (inversePolynomialVector p)) = 0 := by
    intro p
    rw [hp₀]
    exact hinfty p
  obtain ⟨pInf,hpInf⟩ := dualInfinity_is_inversePolynomial G (polynomialVector p₀) h
  exact ⟨p₀,pInf,hp₀,hpInf⟩

end VasiuICM.LaurentDuality
#print axioms VasiuICM.LaurentDuality.transition_annihilator_dualLattice
