import RequestProject.Vasiu.LaurentTransitionFiniteBand
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Int.Interval

/-! Residue representatives are constructed from the DERIVED finite band of
monomial moments. No duality or nondegeneracy hypothesis occurs. -/
noncomputable section
universe u v
open scoped BigOperators
namespace VasiuICM.LaurentDuality
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

 theorem linearMap_ext_monomial
    (ell μ : (ι → LaurentPolynomial K) →ₗ[K] K)
    (h : ∀ i n, ell (monomialVector i n) = μ (monomialVector i n)) : ell = μ := by
  apply LinearMap.pi_ext
  intro i f
  -- Mathlib v4.34: Laurent polynomials are a structure; induct through `AddMonoidAlgebra`.
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simpa only [Pi.single_add, map_add, hf, hg]
  | single n a =>
    have he : (Pi.single i (AddMonoidAlgebra.single n a : LaurentPolynomial K) : ι → LaurentPolynomial K) =
        a • monomialVector i n := by
      ext j m
      by_cases hj : j = i
      · subst j
        simp only [monomialVector, Pi.single_eq_same, Pi.smul_apply,
          laurent_coeff_smul, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp only [mul_one, mul_zero]
      · simp only [monomialVector, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
    rw [he, map_smul, map_smul, h]

 def finiteBandRepresentative
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K) (N : ℕ)
    (hband : ∀ i n, (0 ≤ n ∨ n ≤ -(N : ℤ)) → ell (monomialVector i n) = 0)
    (i : ι) : LaurentPolynomial K :=
  -- Mathlib v4.34: Laurent polynomials are a structure; build one from its coefficients.
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset (Finset.Icc (0 : ℤ) (N : ℤ))
    (fun m => ell (monomialVector i (-1-m))) (by
      intro m hm
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra h
        exact hm (hband i (-1-m) (Or.inl (by omega)))
      · by_contra h
        exact hm (hband i (-1-m) (Or.inr (by omega))))

 theorem finiteBandRepresentative_coeff
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K) (N : ℕ)
    (hband : ∀ i n, (0 ≤ n ∨ n ≤ -(N : ℤ)) → ell (monomialVector i n) = 0)
    (i : ι) (m : ℤ) :
    (finiteBandRepresentative ell N hband i).coeff m = ell (monomialVector i (-1-m)) := rfl

 theorem finiteBandRepresentative_represents
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K) (N : ℕ)
    (hband : ∀ i n, (0 ≤ n ∨ n ≤ -(N : ℤ)) → ell (monomialVector i n) = 0) :
    residuePair (finiteBandRepresentative ell N hband) = ell := by
  apply linearMap_ext_monomial
  intro i n
  rw [residuePair_monomial, finiteBandRepresentative_coeff]
  congr 2
  omega

 theorem transition_annihilator_residue_representative
    (G H : Matrix ι ι (LaurentPolynomial K)) (hGH : G * H = 1)
    (ell : (ι → LaurentPolynomial K) →ₗ[K] K)
    (hzero : ∀ p : ι → Polynomial K, ell (polynomialVector p) = 0)
    (hinfty : ∀ p : ι → Polynomial K, ell (G.mulVec (inversePolynomialVector p)) = 0) :
    ∃ p : ι → Polynomial K, residuePair (polynomialVector p) = ell := by
  obtain ⟨N,hN,hband⟩ := transition_annihilator_finiteBand G H hGH ell hzero hinfty
  let r := finiteBandRepresentative ell N hband
  have hr : ∀ i m, m < 0 → (r i).coeff m = 0 := by
    intro i m hm
    exact hband i (-1-m) (Or.inl (by omega))
  choose p hp using fun i => exists_polynomial_of_nonnegative (r i) (hr i)
  have he : polynomialVector p = r := funext hp
  refine ⟨p,?_⟩
  rw [he]
  exact finiteBandRepresentative_represents ell N hband

end VasiuICM.LaurentDuality
#print axioms VasiuICM.LaurentDuality.transition_annihilator_residue_representative
