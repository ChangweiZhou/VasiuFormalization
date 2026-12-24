import RequestProject.Verified.BoundedAdditiveMatrixFamily
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.NormNum

/-!
# Polynomially represented root families

This file formalizes the adapter implicit in the corrected fourth step of
Vasiu's AE.3 argument: an actual natural additive `GL_n` family whose matrix
coordinates are polynomials of degree `< p` gives a bounded universal matrix
polynomial family.  Additivity and the identity coefficient are derived from
the actual natural family, rather than stored as polynomial identities.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uN uA

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]
variable {p : ℕ}

/-- **Actual polynomially represented root family in the corrected fourth step
of AE.3.**  The fields are the natural `GL_n` family, its coordinate
polynomials, and their functorial representation formula; no bounded family or
truncated-exponential identification is stored. -/
structure PolynomiallyRepresentedRootFamily
    (R : Type uR) [CommRing R] (n : Type uN) [Fintype n] [DecidableEq n] where
  family : RootMatrixOneParameterFamily.{uR, uN, uR} R n
  coordinatePolynomial : Matrix n n (Polynomial R)
  represents : ∀ (A : Type uR) [CommRing A] [Algebra R A] (t : A) (i j : n),
    ((family.map A t : Matrix n n A) i j) =
      Polynomial.eval₂ (algebraMap R A) t (coordinatePolynomial i j)

/-- **Degree and differential data supplied by an actual represented root
family in the corrected fourth step of AE.3.**  Identity and additivity are not
fields: they are derived from `family.map_zero` and `family.map_add`. -/
structure BoundedPolynomialRootFamilyData
    (p : ℕ) (R : Type uR) [CommRing R]
    (n : Type uN) [Fintype n] [DecidableEq n] where
  polynomialFamily : PolynomiallyRepresentedRootFamily R n
  degree_lt : ∀ i j, (polynomialFamily.coordinatePolynomial i j).degree < p
  differential : Matrix n n R
  coeff_one : ∀ i j, (polynomialFamily.coordinatePolynomial i j).coeff 1 =
    differential i j
  two_le : 2 ≤ p
  factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)

namespace BoundedPolynomialRootFamilyData

/-- **Bounded coefficient family extracted from the actual coordinate
polynomials in the corrected fourth step of AE.3.** -/
def toBoundedMatrixPolynomialFamily
    (D : BoundedPolynomialRootFamilyData p R n) :
    BoundedMatrixPolynomialFamily p n R where
  coeff k i j := (D.polynomialFamily.coordinatePolynomial i j).coeff (k : ℕ)

/-- **Exact reconstruction of every actual coordinate polynomial from its
bounded coefficients in the corrected fourth step of AE.3.** -/
theorem coordinatePolynomial_eq_universalPolynomial
    (D : BoundedPolynomialRootFamilyData p R n) :
    D.polynomialFamily.coordinatePolynomial =
      D.toBoundedMatrixPolynomialFamily.universalPolynomial := by
  ext i j
  simp [BoundedMatrixPolynomialFamily.universalPolynomial, toBoundedMatrixPolynomialFamily]
  rename_i k
  -- Mathlib Dec 2026: the first `simp` already reaches the coefficient sum.
  by_cases hdeg : k < p
  · rw [Finset.sum_eq_single ⟨k, hdeg⟩]
    · simp
    · intro x hx hne
      simp; intro heq; exact (hne (Fin.ext heq.symm)).elim
    · norm_num
  · have hdeg_lt : (D.polynomialFamily.coordinatePolynomial i j).degree < k := by
      have h1 : (D.polynomialFamily.coordinatePolynomial i j).degree < (p : WithBot ℕ) := D.degree_lt i j
      have h2 : (p : ℕ) ≤ k := not_lt.mp hdeg
      exact lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr h2)
    have hcoeff : (D.polynomialFamily.coordinatePolynomial i j).coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt
    rw [hcoeff]
    rw [Finset.sum_eq_zero]
    intro x _
    simp [show k ≠ ↑x from fun heq => hdeg (heq ▸ x.2)]

/-- **The genuine universal bivariate additive identity derived from the
actual natural-family law in the corrected fourth step of AE.3.**  The proof
evaluates the family at the two universal variables in
`MvPolynomial (Fin 2) R`; it does not use pointwise polynomial extensionality
over `R`. -/
theorem toBoundedMatrixPolynomialFamily_isAdditive
    (D : BoundedPolynomialRootFamilyData p R n) :
    D.toBoundedMatrixPolynomialFamily.IsAdditive := by
  -- First, establish that family.map equals evalOver
  have family_map_eq_evalOver : ∀ (A : Type uR) [CommRing A] [Algebra R A] (t : A),
      (D.polynomialFamily.family.map A t : Matrix n n A) =
      D.toBoundedMatrixPolynomialFamily.evalOver A t := by
    intro A _ _ t
    ext i j
    rw [D.polynomialFamily.represents A t i j]
    simp [BoundedMatrixPolynomialFamily.evalOver, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    rw [Polynomial.eval₂_eq_sum_range]
    simp [toBoundedMatrixPolynomialFamily]
    have hp0 : 0 < p := by exact Nat.zero_lt_of_lt D.two_le
    have hnd : (D.polynomialFamily.coordinatePolynomial i j).natDegree < p := by
      have hdeg : (D.polynomialFamily.coordinatePolynomial i j).degree < p := D.degree_lt i j
      by_cases hzero : D.polynomialFamily.coordinatePolynomial i j = 0
      · simp [hzero, hp0]
      · exact Polynomial.natDegree_lt_iff_degree_lt hzero |>.mpr hdeg
    -- Both sides are sums; rewrite RHS to range p, then use that coeffs > natDegree are zero
    simp_rw [mul_comm]
    -- LHS: sum over range (natDegree + 1), RHS: sum over Fin p
    -- First extend LHS to range p by adding zero terms
    rw [show (∑ x : Fin p, t ^ ↑x * (algebraMap R A) ((D.polynomialFamily.coordinatePolynomial i j).coeff ↑x)) =
        ∑ x ∈ Finset.range p, t ^ x * (algebraMap R A) ((D.polynomialFamily.coordinatePolynomial i j).coeff x) by
      rw [Finset.sum_range]]
    apply Finset.sum_subset (Finset.range_mono (by omega : (D.polynomialFamily.coordinatePolynomial i j).natDegree + 1 ≤ p))
    · intro x hx hxn
      have hxge : x ≥ (D.polynomialFamily.coordinatePolynomial i j).natDegree + 1 := by
        simp_all [Finset.mem_range]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (D.polynomialFamily.coordinatePolynomial i j).natDegree < x), map_zero, mul_zero]
  -- Now use family.map_add to prove IsAdditive
  unfold BoundedMatrixPolynomialFamily.IsAdditive
  -- Apply family_map_eq_evalOver to convert to evalOver equality
  have hadd := D.polynomialFamily.family.map_add (MvPolynomial (Fin 2) R) (MvPolynomial.X 0) (MvPolynomial.X 1)
  have h1 := family_map_eq_evalOver (A := MvPolynomial (Fin 2) R) (MvPolynomial.X 0 + MvPolynomial.X 1)
  have h2 := family_map_eq_evalOver (A := MvPolynomial (Fin 2) R) (MvPolynomial.X 0)
  have h3 := family_map_eq_evalOver (A := MvPolynomial (Fin 2) R) (MvPolynomial.X 1)
  simp [BoundedMatrixPolynomialFamily.evalOver, BoundedMatrixPolynomialFamily.bivariateAdd, BoundedMatrixPolynomialFamily.bivariateAt, Matrix.mul_apply] at h1 h2 h3 ⊢
  rw [← h1, ← h2, ← h3]
  rw [hadd, Matrix.GeneralLinearGroup.coe_mul]

/-- **The identity coefficient derived from the actual natural-family value at
zero in the corrected fourth step of AE.3.** -/
theorem toBoundedMatrixPolynomialFamily_isUnital
    (D : BoundedPolynomialRootFamilyData p R n) :
    D.toBoundedMatrixPolynomialFamily.IsUnital := by
  intro hp
  ext i j
  have hzero := D.polynomialFamily.represents (A := Polynomial R) (0 : Polynomial R) i j
  rw [D.polynomialFamily.family.map_zero (Polynomial R)] at hzero
  change (D.polynomialFamily.coordinatePolynomial i j).coeff 0 = (1 : Matrix n n R) i j
  rw [Polynomial.eval₂_at_zero] at hzero
  have hc := congrArg (fun q : Polynomial R => q.coeff 0) hzero.symm
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij] at hc ⊢ <;> exact hc

/-- **The differential of the extracted bounded family is the supplied exact
linear coordinate coefficient from the corrected fourth step of AE.3.** -/
theorem toBoundedMatrixPolynomialFamily_differentialIs
    (D : BoundedPolynomialRootFamilyData p R n) :
    D.toBoundedMatrixPolynomialFamily.DifferentialIs D.differential := by
  intro hp
  ext i j
  exact D.coeff_one i j

/-- **The actual represented family is evaluation of its extracted bounded
coefficient family over every extension algebra in the corrected fourth step
of AE.3.** -/
theorem family_coe_eq_evalOver
    (D : BoundedPolynomialRootFamilyData p R n)
    (A : Type uR) [CommRing A] [Algebra R A] (t : A) :
    (D.polynomialFamily.family.map A t : Matrix n n A) =
      D.toBoundedMatrixPolynomialFamily.evalOver A t := by
  ext i j
  rw [D.polynomialFamily.represents]
  have hpoly := congrFun₂ D.coordinatePolynomial_eq_universalPolynomial i j
  rw [hpoly]
  simp only [BoundedMatrixPolynomialFamily.universalPolynomial,
    BoundedMatrixPolynomialFamily.evalOver, Matrix.sum_apply, Matrix.smul_apply,
    Polynomial.eval₂_finsetSum, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, smul_eq_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm]

/-- **An actual polynomially represented additive root family of degree `< p`
is the canonical truncated-exponential natural family over every extension
algebra and every parameter, as required in the corrected fourth step of
AE.3.** -/
theorem polynomiallyRepresentedRootFamily_eq_truncatedExponential
    (D : BoundedPolynomialRootFamilyData p R n)
    (A : Type uR) [CommRing A] [Algebra R A] (t : A) :
    ((D.polynomialFamily.family.map A t : Matrix n n A)) =
      ((rootMatrixOneParameter_natural (lt_of_lt_of_le (by decide : 0 < 2) D.two_le)
        D.factorialUnits
        D.differential
        (D.toBoundedMatrixPolynomialFamily.bounded_additive_differential_pow_p_eq_zero
          D.differential D.two_le
          D.toBoundedMatrixPolynomialFamily_isAdditive
          D.toBoundedMatrixPolynomialFamily_isUnital
          D.toBoundedMatrixPolynomialFamily_differentialIs
          D.factorialUnits)).map A t : Matrix n n A) := by
  rw [D.family_coe_eq_evalOver]
  symm
  exact D.toBoundedMatrixPolynomialFamily.boundedAdditiveNaturalFamily_coe_eq_evalOver
    D.differential D.two_le D.toBoundedMatrixPolynomialFamily_isAdditive
    D.toBoundedMatrixPolynomialFamily_isUnital
    D.toBoundedMatrixPolynomialFamily_differentialIs D.factorialUnits A t

end BoundedPolynomialRootFamilyData
end VasiuICM

#print axioms VasiuICM.BoundedPolynomialRootFamilyData.coordinatePolynomial_eq_universalPolynomial
#print axioms VasiuICM.BoundedPolynomialRootFamilyData.toBoundedMatrixPolynomialFamily_isAdditive
#print axioms VasiuICM.BoundedPolynomialRootFamilyData.polynomiallyRepresentedRootFamily_eq_truncatedExponential
