import RequestProject.Vasiu.LaurentChartResidueVanishing
import Mathlib.Data.Matrix.Mul
import Lean.Elab.Tactic.Omega

/-! Finite Laurent-vector coefficient pairing. This is an algebra kernel only;
no geometric transition or perfectness is assumed. -/
noncomputable section
universe u v
open scoped BigOperators
namespace VasiuICM.LaurentDuality
open LaurentPolynomial
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

 def polynomialVector (p : ι → Polynomial K) : ι → LaurentPolynomial K :=
  fun i => Polynomial.toLaurent (p i)
 def inversePolynomialVector (p : ι → Polynomial K) : ι → LaurentPolynomial K :=
  fun i => LaurentPolynomial.invert (Polynomial.toLaurent (p i))
 def monomialVector (i : ι) (n : ℤ) : ι → LaurentPolynomial K :=
  Pi.single i (LaurentPolynomial.T n)

 theorem exists_polynomial_of_nonnegative (f : LaurentPolynomial K)
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) :
    ∃ p : Polynomial K, Polynomial.toLaurent p = f := by
  classical
  let p : Polynomial K := ∑ n ∈ f.coeff.support, Polynomial.monomial n.toNat (f.coeff n)
  refine ⟨p,?_⟩
  change Polynomial.toLaurent (∑ n ∈ f.coeff.support, Polynomial.monomial n.toNat (f.coeff n)) = f
  rw [map_sum]
  calc
    ∑ n ∈ f.coeff.support, Polynomial.toLaurent (Polynomial.monomial n.toNat (f.coeff n)) =
        ∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnonneg : 0 ≤ n := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hn) (hf n (lt_of_not_ge h))
      simp only [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hnonneg,
        ← LaurentPolynomial.single_eq_C_mul_T]
    _ = f := AddMonoidAlgebra.sum_coeff_single f

 theorem exists_inversePolynomial_of_nonpositive (f : LaurentPolynomial K)
    (hf : ∀ n : ℤ, 0 < n → f.coeff n = 0) :
    ∃ p : Polynomial K, LaurentPolynomial.invert (Polynomial.toLaurent p) = f := by
  obtain ⟨p,hp⟩ := exists_polynomial_of_nonnegative (LaurentPolynomial.invert f)
    (fun n hn => by simpa only [LaurentPolynomial.invert_apply] using! hf (-n) (by omega))
  refine ⟨p,?_⟩
  rw [hp, LaurentPolynomial.involutive_invert]

 theorem laurent_coeff_add (p q : LaurentPolynomial K) (n : ℤ) :
    (p+q).coeff n = p.coeff n + q.coeff n := rfl
 theorem laurent_coeff_smul (a : K) (p : LaurentPolynomial K) (n : ℤ) :
    (a • p).coeff n = a * p.coeff n := rfl

 def residuePair (r : ι → LaurentPolynomial K) : (ι → LaurentPolynomial K) →ₗ[K] K where
  toFun v := ∑ i, (r i * v i).coeff (-1)
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, laurent_coeff_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, mul_smul_comm, laurent_coeff_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]

 theorem residuePair_monomial (r : ι → LaurentPolynomial K) (i : ι) (n : ℤ) :
    residuePair r (monomialVector i n) = (r i).coeff (-1-n) := by
  classical
  change (∑ j, (r j * (Pi.single i (LaurentPolynomial.T n) : ι → LaurentPolynomial K) j).coeff
    (-1)) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, show (-1 : ℤ) = (-1 - n) + n by ring]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_add, mul_one]
    congr 1
    ring
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

 theorem monomialVector_nonnegative (i : ι) (n : ℤ) (hn : 0 ≤ n) :
    ∃ p : ι → Polynomial K, polynomialVector p = monomialVector (K:=K) i n := by
  refine ⟨Pi.single i (Polynomial.X ^ n.toNat),?_⟩
  ext j
  by_cases h : j = i
  · subst j
    simp [polynomialVector, monomialVector, Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hn]
  · simp [polynomialVector, monomialVector, Pi.single_eq_of_ne h]

 theorem inversePolynomialVector_of_nonpositive (v : ι → LaurentPolynomial K)
    (hv : ∀ i n, 0 < n → (v i).coeff n = 0) :
    ∃ p : ι → Polynomial K, inversePolynomialVector p = v := by
  choose p hp using fun i => exists_inversePolynomial_of_nonpositive (v i) (hv i)
  exact ⟨p,funext hp⟩

end VasiuICM.LaurentDuality
#print axioms VasiuICM.LaurentDuality.residuePair_monomial
#print axioms VasiuICM.LaurentDuality.exists_polynomial_of_nonnegative
