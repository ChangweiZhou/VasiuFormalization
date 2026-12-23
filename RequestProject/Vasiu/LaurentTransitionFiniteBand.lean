import RequestProject.Vasiu.LaurentVectorResidue

/-! The finite band is DERIVED from a genuine inverse transition matrix.
No finite-support or residue-representability premise is supplied. -/
noncomputable section
universe u v
open scoped BigOperators
namespace VasiuICM.LaurentDuality
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

 theorem matrix_coeff_upper_bound (H : Matrix ι ι (LaurentPolynomial K)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i j m, (N : ℤ) ≤ m → (H i j).coeff m = 0 := by
  classical
  let s : Finset ℤ := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (H i j).coeff.support
  let N := s.sup Int.toNat + 1
  refine ⟨N,by omega,?_⟩
  intro i j m hm
  by_contra hz
  have hmem : m ∈ s := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finsupp.mem_support_iff.mpr hz⟩⟩
  have hb : m.toNat ≤ s.sup Int.toNat := Finset.le_sup hmem
  dsimp only [N] at hm
  omega

 theorem inverseTransition_monomial_is_inversePolynomial
    (H : Matrix ι ι (LaurentPolynomial K)) (N : ℕ)
    (hN : ∀ i j m, (N : ℤ) ≤ m → (H i j).coeff m = 0)
    (i : ι) (n : ℤ) (hn : n ≤ -(N : ℤ)) :
    ∃ p : ι → Polynomial K,
      inversePolynomialVector p = H.mulVec (monomialVector i n) := by
  apply inversePolynomialVector_of_nonpositive
  intro j m hm
  change (H.mulVec (Pi.single i (LaurentPolynomial.T n)) j).coeff m = 0
  rw [Matrix.mulVec_single]
  change (show LaurentPolynomial K from H j i * LaurentPolynomial.T n).coeff m = 0
  have hc : (show LaurentPolynomial K from H j i * LaurentPolynomial.T n).coeff m =
      (H j i).coeff (m-n) := by
    have := AddMonoidAlgebra.coeff_mul_single_add (H j i) (1 : K) n (m - n)
    simpa only [LaurentPolynomial.T, mul_one, sub_add_cancel] using this
  rw [hc]
  exact hN j i (m-n) (by omega)

 theorem transition_annihilator_finiteBand
    (G H : Matrix ι ι (LaurentPolynomial K)) (hGH : G * H = 1)
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K)
    (hzero : ∀ p : ι → Polynomial K, ell (polynomialVector p) = 0)
    (hinfty : ∀ p : ι → Polynomial K, ell (G.mulVec (inversePolynomialVector p)) = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ i n,
      (0 ≤ n ∨ n ≤ -(N : ℤ)) → ell (monomialVector i n) = 0 := by
  obtain ⟨N,hNpos,hN⟩ := matrix_coeff_upper_bound H
  refine ⟨N,hNpos,?_⟩
  intro i n hn
  rcases hn with hn | hn
  · obtain ⟨p,hp⟩ := monomialVector_nonnegative (K:=K) i n hn
    rw [← hp]
    exact hzero p
  · obtain ⟨p,hp⟩ := inverseTransition_monomial_is_inversePolynomial H N hN i n hn
    have he : G.mulVec (inversePolynomialVector p) = monomialVector i n := by
      rw [hp, Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]
    exact he ▸ hinfty p

end VasiuICM.LaurentDuality
#print axioms VasiuICM.LaurentDuality.transition_annihilator_finiteBand
