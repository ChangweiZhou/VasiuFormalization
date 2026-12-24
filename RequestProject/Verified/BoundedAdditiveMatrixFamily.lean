import RequestProject.Verified.RootMatrixOneParameter
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic

/-!
# Bounded-degree additive matrix polynomial families

This file supplies the polynomial representations needed for the corrected
AE.3 bounded-degree uniqueness argument.  The group law is deliberately an
identity in a universal bivariate polynomial ring, rather than pointwise
agreement over the base ring.

The coefficient chain and arbitrary-extension-algebra natural-family
identification are complete.  The remaining source-facing boundary is the
construction of the actual represented Chevalley polynomial family.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uN uS uA uB

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]
variable {p : ℕ}

/-- **Degree-`<p` matrix polynomial family in the corrected fourth step of
AE.3.**  The coefficient at `k : Fin p` is the coefficient of `T^k`. -/
structure BoundedMatrixPolynomialFamily (p : ℕ) (n : Type uN) (R : Type uR)
    [Fintype n] [DecidableEq n] [CommRing R] where
  coeff : Fin p → Matrix n n R

namespace BoundedMatrixPolynomialFamily

/-- **Evaluation of a degree-`<p` matrix polynomial family in the corrected
fourth step of AE.3.** -/
def eval (F : BoundedMatrixPolynomialFamily p n R) (t : R) : Matrix n n R :=
  ∑ k : Fin p, t ^ (k : ℕ) • F.coeff k

/-- **Evaluation over an arbitrary commutative extension algebra in the
corrected fourth step of AE.3.**  The parameter is an arbitrary element of the
extension algebra, not necessarily the image of a base-ring element. -/
def evalOver (F : BoundedMatrixPolynomialFamily p n R)
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) : Matrix n n A :=
  ∑ k : Fin p, t ^ (k : ℕ) • (F.coeff k).map (algebraMap R A)

/-- **Base-algebra specialization of arbitrary-algebra evaluation in AE.3.** -/
@[simp] theorem evalOver_base (F : BoundedMatrixPolynomialFamily p n R) (t : R) :
    F.evalOver R t = F.eval t := by
  ext i j
  simp [evalOver, eval, Matrix.sum_apply, Matrix.smul_apply]

/-- **Entrywise formula for arbitrary-algebra evaluation in AE.3.** -/
theorem evalOver_add_coeffwise (F : BoundedMatrixPolynomialFamily p n R)
    (A : Type uA) [CommRing A] [Algebra R A] (s t : A) (i j : n) :
    F.evalOver A (s + t) i j =
      ∑ k : Fin p, (s + t) ^ (k : ℕ) * algebraMap R A (F.coeff k i j) := by
  simp [evalOver, Matrix.sum_apply, Matrix.smul_apply]

/-- **Naturality of arbitrary-algebra evaluation in the corrected AE.3
bounded-family argument.** -/
theorem evalOver_map (F : BoundedMatrixPolynomialFamily p n R)
    (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (t : A) :
    (F.evalOver A t).map f = F.evalOver B (f t) := by
  ext i j
  simp [evalOver, Matrix.sum_apply, Matrix.smul_apply, AlgHom.commutes]

/-- **Scalar extension of a bounded polynomial family in AE.3.** -/
def mapFamily (F : BoundedMatrixPolynomialFamily p n R)
    {A : Type uA} [CommRing A] (f : R →+* A) :
    BoundedMatrixPolynomialFamily p n A where
  coeff k := (F.coeff k).map f

/-- **Universal one-variable polynomial matrix associated to the bounded
family in the corrected fourth step of AE.3.** -/
noncomputable def universalPolynomial (F : BoundedMatrixPolynomialFamily p n R) :
    Matrix n n (Polynomial R) :=
  ∑ k : Fin p, ((Polynomial.X ^ (k : ℕ) : Polynomial R)) •
    (F.coeff k).map Polynomial.C

/-- **Universal matrix polynomial at one selected variable of the bivariate
ring used for the corrected AE.3 additive law.** -/
noncomputable def bivariateAt (F : BoundedMatrixPolynomialFamily p n R)
    (v : Fin 2) : Matrix n n (MvPolynomial (Fin 2) R) :=
  ∑ k : Fin p, ((MvPolynomial.X v ^ (k : ℕ) : MvPolynomial (Fin 2) R)) •
    (F.coeff k).map MvPolynomial.C

/-- **Universal matrix polynomial at the sum of the two variables in the
corrected AE.3 additive law.** -/
noncomputable def bivariateAdd (F : BoundedMatrixPolynomialFamily p n R) :
    Matrix n n (MvPolynomial (Fin 2) R) :=
  ∑ k : Fin p,
    (((MvPolynomial.X 0 + MvPolynomial.X 1) ^ (k : ℕ) :
      MvPolynomial (Fin 2) R)) • (F.coeff k).map MvPolynomial.C

/-- **The actual universal polynomial group law required in the corrected
fourth step of AE.3.**  This is stronger than equality at all base-ring points. -/
def IsAdditive (F : BoundedMatrixPolynomialFamily p n R) : Prop :=
  F.bivariateAdd = F.bivariateAt 0 * F.bivariateAt 1

/-- **Identity constant coefficient for the corrected AE.3 bounded family.** -/
def IsUnital (F : BoundedMatrixPolynomialFamily p n R) : Prop :=
  ∀ hp : 0 < p, F.coeff ⟨0, hp⟩ = 1

/-- **Prescribed differential (linear coefficient) for the corrected AE.3
bounded family, with the `p ≤ 1` cases handled by the quantified bound.** -/
def DifferentialIs (F : BoundedMatrixPolynomialFamily p n R)
    (X : Matrix n n R) : Prop :=
  ∀ hp : 1 < p, F.coeff ⟨1, hp⟩ = X

/-- **Value at zero of arbitrary-algebra evaluation in AE.3.** -/
theorem evalOver_zero (F : BoundedMatrixPolynomialFamily p n R)
    (hone : F.IsUnital) (A : Type uA) [CommRing A] [Algebra R A] (hp : 0 < p) :
    F.evalOver A 0 = 1 := by
  unfold evalOver
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · simp [hone hp]
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := by
      intro h
      apply hk
      exact Fin.ext h
    simp [hk0]
  · simp

/-- **Scalar extension preserves the universal additive identity in AE.3.** -/
theorem mapFamily_isAdditive (F : BoundedMatrixPolynomialFamily p n R)
    (hadd : F.IsAdditive) {A : Type uA} [CommRing A] (f : R →+* A) :
    (F.mapFamily f).IsAdditive := by
  unfold IsAdditive at hadd ⊢
  have hbadd : (F.mapFamily f).bivariateAdd =
      F.bivariateAdd.map (MvPolynomial.map f) := by
    ext i j
    simp [bivariateAdd, mapFamily, Matrix.sum_apply, Matrix.smul_apply]
  have hbat (v : Fin 2) : (F.mapFamily f).bivariateAt v =
      (F.bivariateAt v).map (MvPolynomial.map f) := by
    ext i j
    simp [bivariateAt, mapFamily, Matrix.sum_apply, Matrix.smul_apply]
  rw [hbadd, hbat, hbat, ← Matrix.map_mul, hadd]

/-- **Scalar extension preserves the identity coefficient in AE.3.** -/
theorem mapFamily_isUnital (F : BoundedMatrixPolynomialFamily p n R)
    (hone : F.IsUnital) {A : Type uA} [CommRing A] (f : R →+* A) :
    (F.mapFamily f).IsUnital := by
  intro hp
  simp [mapFamily, hone hp]

/-- **Scalar extension preserves the differential matrix in AE.3.** -/
theorem mapFamily_differentialIs (F : BoundedMatrixPolynomialFamily p n R)
    (X : Matrix n n R) (hdiff : F.DifferentialIs X)
    {A : Type uA} [CommRing A] (f : R →+* A) :
    (F.mapFamily f).DifferentialIs (X.map f) := by
  intro hp
  simp [mapFamily, hdiff hp]

/-- **Evaluation of the corrected AE.3 bounded family commutes with an
arbitrary scalar-extension ring map.** -/
theorem eval_map (F : BoundedMatrixPolynomialFamily p n R)
    {S : Type uS} [CommRing S] (f : R →+* S) (t : R) :
    (F.eval t).map f =
      ∑ k : Fin p, (f t) ^ (k : ℕ) • (F.coeff k).map f := by
  ext i j
  simp [eval, Matrix.sum_apply, Matrix.smul_apply]


/-- **Nested-polynomial realization of the two universal variables in the
corrected AE.3 coefficient extraction:** variable `0` is the inner variable
and variable `1` is the outer variable. -/
noncomputable def twoVarToNested :
    MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

@[simp] theorem twoVarToNested_C (r : R) :
    twoVarToNested (R := R) (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simp [twoVarToNested]

@[simp] theorem twoVarToNested_X_zero :
    twoVarToNested (R := R) (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [twoVarToNested]

@[simp] theorem twoVarToNested_X_one :
    twoVarToNested (R := R) (MvPolynomial.X 1) = Polynomial.X := by
  simp [twoVarToNested, show (1 : Fin 2) ≠ 0 by decide]

/-- **Coefficient of inner degree `a` and outer degree `b` in the nested
polynomial realization used for the corrected AE.3 additive law.** -/
noncomputable def nestedCoeff (a b : ℕ) (q : Polynomial (Polynomial R)) : R :=
  (q.coeff b).coeff a

/-- **Entrywise nested coefficient extraction for universal matrix
polynomials in the corrected AE.3 argument.** -/
noncomputable def matrixNestedCoeff (a b : ℕ)
    (Q : Matrix n n (Polynomial (Polynomial R))) : Matrix n n R :=
  fun i j => nestedCoeff a b (Q i j)

@[simp] theorem nestedCoeff_zero (a b : ℕ) : nestedCoeff (R := R) a b 0 = 0 := by
  simp [nestedCoeff]

@[simp] theorem nestedCoeff_add (a b : ℕ) (q r : Polynomial (Polynomial R)) :
    nestedCoeff a b (q + r) = nestedCoeff a b q + nestedCoeff a b r := by
  simp [nestedCoeff]

/-- **The binomial coefficient extracted from the universal polynomial
`(S+T)^k` in the corrected AE.3 bounded-family argument.** -/
theorem nestedCoeff_add_pow (a b k : ℕ) :
    nestedCoeff (R := R) a b
      ((Polynomial.C Polynomial.X + Polynomial.X) ^ k) =
      if a + b = k then (Nat.choose k a : R) else 0 := by
  rw [show (Polynomial.C (Polynomial.X : Polynomial R) + Polynomial.X) =
    (Polynomial.X : Polynomial (Polynomial R)) + Polynomial.C Polynomial.X by ring]
  have hcomm : Commute (Polynomial.X : Polynomial (Polynomial R)) (Polynomial.C Polynomial.X) :=
    Commute.all _ _
  rw [Commute.add_pow hcomm]
  simp [nestedCoeff]
  -- Key: (C X)^m = C(X^m)
  have hC_pow : ∀ m : ℕ, (Polynomial.C (Polynomial.X : Polynomial R)) ^ m = Polynomial.C (Polynomial.X ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← Polynomial.C_mul, pow_succ]
  simp_rw [hC_pow]
  -- For any polynomial P: (X^x * C P).coeff b = if x = b then P else 0
  have hcoeff_mul : ∀ (x b : ℕ) (P : Polynomial R),
    ((Polynomial.X ^ x * Polynomial.C P : Polynomial (Polynomial R)).coeff b) = if x = b then P else 0 := by
    intro x b P
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    congr 1 <;> try rfl
    simp [eq_comm]
  -- Simplify the sum: first apply hcoeff_mul
  simp_rw [hcoeff_mul]
  -- Now simplify: (if x = b then X^{k-x} else 0).coeff a = if x = b ∧ a = k-x then 1 else 0
  have hcoeff_term : ∀ (x a : ℕ),
    ((if x = b then Polynomial.X ^ (k - x) else 0 : Polynomial R).coeff a) =
    if x = b ∧ a = k - x then 1 else 0 := by
    intro x a
    by_cases hx : x = b <;> simp [hx, Polynomial.coeff_X_pow]
  -- Apply hcoeff_term to simplify the sum
  simp_rw [hcoeff_term]
  -- Simplify: the sum is choose k b if a + b = k, else 0
  by_cases hab : a + b = k
  · -- Case a + b = k: the sum equals choose k a
    rw [if_pos hab]
    -- When a + b = k, the only non-zero term is at x = b
    rw [Finset.sum_eq_single b]
    · have ha : a = k - b := by omega
      simp [ha]
      exact congrArg ((↑) : ℕ → R) (Nat.choose_symm (by omega : b ≤ k)).symm
    · intro x hx hx'
      simp [hx']
    · intro hb'
      simp at hb'
      omega
  · -- Case a + b ≠ k: the sum is 0
    rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hx' : x = b
    · rw [hx']
      simp
      have ha_ne : ¬(a = k - b) := fun h => hab (by
        have := Finset.mem_range.mp hx
        omega)
      simp [ha_ne]
    · simp [hx']


/-- **Nested coefficient of the mapped universal sum matrix in the corrected
AE.3 bounded-family argument.** -/
theorem matrixNestedCoeff_bivariateAdd
    (F : BoundedMatrixPolynomialFamily p n R) (a b : ℕ)
    (hab : a + b < p) :
    matrixNestedCoeff a b (F.bivariateAdd.map twoVarToNested) =
      (Nat.choose (a + b) a : R) • F.coeff ⟨a + b, hab⟩ := by
  unfold matrixNestedCoeff
  unfold bivariateAdd
  ext i j
  simp (config := { decide := true }) only [Matrix.map_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [map_sum]
  simp_rw [smul_eq_mul]
  simp_rw [map_mul]
  simp_rw [map_pow]
  simp_rw [map_add]
  simp_rw [twoVarToNested_X_zero, twoVarToNested_X_one]
  simp_rw [Matrix.map_apply]
  simp_rw [twoVarToNested_C]
  unfold nestedCoeff
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul_C]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul_C]
  have h : ∀ x : Fin p, (((Polynomial.C (Polynomial.X : Polynomial R) + Polynomial.X) ^ (x : ℕ)).coeff b).coeff a = 
      nestedCoeff a b ((Polynomial.C (Polynomial.X : Polynomial R) + Polynomial.X) ^ (x : ℕ)) := by
    intro x
    rfl
  simp_rw [h, nestedCoeff_add_pow]
  rw [Finset.sum_eq_single ⟨a + b, hab⟩]
  · simp
  · intro x _ hx
    simp
    intro heq
    exact False.elim (hx (Fin.ext heq.symm))
  · intro hx
    simp at hx


/-- **Above the degree bound, the nested coefficient of the mapped universal
sum matrix vanishes in the corrected AE.3 bounded-family argument.** -/
theorem matrixNestedCoeff_bivariateAdd_eq_zero
    (F : BoundedMatrixPolynomialFamily p n R) (a b : ℕ)
    (hab : p ≤ a + b) :
    matrixNestedCoeff a b (F.bivariateAdd.map twoVarToNested) = 0 := by
  unfold matrixNestedCoeff
  unfold bivariateAdd
  ext i j
  simp (config := { decide := true }) only [Matrix.map_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [map_sum]
  simp_rw [smul_eq_mul]
  simp_rw [map_mul]
  simp_rw [map_pow]
  simp_rw [map_add]
  simp_rw [twoVarToNested_X_zero, twoVarToNested_X_one]
  simp_rw [Matrix.map_apply]
  simp_rw [twoVarToNested_C]
  unfold nestedCoeff
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul_C]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul_C]
  have h : ∀ x : Fin p, (((Polynomial.C (Polynomial.X : Polynomial R) + Polynomial.X) ^ (x : ℕ)).coeff b).coeff a = 
      nestedCoeff a b ((Polynomial.C (Polynomial.X : Polynomial R) + Polynomial.X) ^ (x : ℕ)) := by
    intro x
    rfl
  simp_rw [h, nestedCoeff_add_pow]
  simp (config := { decide := true }) [show ∀ x : Fin p, a + b ≠ x from by omega]

/-- **The zero-variable factor in the corrected AE.3 argument becomes an outer
constant polynomial.** -/
theorem twoVarToNested_bivariateAt_zero_apply
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n) :
    (F.bivariateAt 0).map twoVarToNested i j =
      Polynomial.C (F.universalPolynomial i j) := by
  unfold bivariateAt universalPolynomial
  -- Mathlib Dec 2026: unfold the matrix entries first, then compare term by term.
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, twoVarToNested_X_zero, twoVarToNested_C]

/-- **The one-variable factor in the corrected AE.3 argument becomes an outer
polynomial with constant inner coefficients.** -/
theorem twoVarToNested_bivariateAt_one_apply
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n) :
    (F.bivariateAt 1).map twoVarToNested i j =
      ∑ k : Fin p, Polynomial.X ^ (k : ℕ) *
        Polynomial.C (Polynomial.C (F.coeff k i j)) := by
  unfold bivariateAt
  simp [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, twoVarToNested_X_one, twoVarToNested_C]

/-- **Outer coefficient below the degree bound for the one-variable factor in
the corrected AE.3 argument.** -/
theorem twoVarToNested_bivariateAt_one_coeff
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n)
    (b : ℕ) (hb : b < p) :
    ((F.bivariateAt 1).map twoVarToNested i j).coeff b =
      Polynomial.C (F.coeff ⟨b, hb⟩ i j) := by
  rw [twoVarToNested_bivariateAt_one_apply]
  simp [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨b, hb⟩]
  · simp
  · intro x _ hx
    simp_all [Fin.ext_iff]
    tauto
  · simp

/-- **Outer coefficients at or above the degree bound vanish for the
one-variable factor in the corrected AE.3 argument.** -/
theorem twoVarToNested_bivariateAt_one_coeff_eq_zero
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n)
    (b : ℕ) (hb : p ≤ b) :
    ((F.bivariateAt 1).map twoVarToNested i j).coeff b = 0 := by
  rw [twoVarToNested_bivariateAt_one_apply]
  simp
  apply Finset.sum_eq_zero
  intro x _
  simp
  omega

/-- **Inner coefficient of the outer-constant zero-variable factor in the
corrected AE.3 argument.** -/
theorem twoVarToNested_bivariateAt_zero_nestedCoeff
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n)
    (a : ℕ) (ha : a < p) :
    nestedCoeff a 0 ((F.bivariateAt 0).map twoVarToNested i j) =
      F.coeff ⟨a, ha⟩ i j := by
  unfold bivariateAt
  simp [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, twoVarToNested_X_zero, twoVarToNested_C]
  unfold nestedCoeff
  rw [Polynomial.finsetSum_coeff]
  have h3 : ∀ x : Fin p, (Polynomial.C (Polynomial.X : Polynomial R) ^ x.val).coeff 0 = Polynomial.X ^ x.val := by
    intro x
    rw [← Polynomial.C_pow, Polynomial.coeff_C]
    rfl
  have h2 : ∀ x : Fin p, (Polynomial.C (Polynomial.X : Polynomial R) ^ x.val *
      Polynomial.C (Polynomial.C (F.coeff x i j))).coeff 0 =
      Polynomial.X ^ x.val * Polynomial.C (F.coeff x i j) := by
    intro x
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [h3]
  rw [Finset.sum_congr rfl (fun x _ => by rw [h2])]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hba
    by_cases h : a = ↑b
    · exact absurd (Fin.ext h.symm) hba
    · simp [h]
  · intro h
    exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin p)) h

/-- **Positive outer coefficients of the zero-variable factor vanish in the
corrected AE.3 argument.** -/
theorem twoVarToNested_bivariateAt_zero_coeff_eq_zero
    (F : BoundedMatrixPolynomialFamily p n R) (i j : n)
    (b : ℕ) (hb : 0 < b) :
    ((F.bivariateAt 0).map twoVarToNested i j).coeff b = 0 := by
  unfold bivariateAt
  simp [Matrix.map_apply, Matrix.sum_apply, map_pow]
  apply Finset.sum_eq_zero
  intro x _
  rw [← Polynomial.C_pow, Polynomial.coeff_C]
  simp [ne_of_gt hb]

/-- **Separated-variable scalar product coefficient in the corrected AE.3
argument.** -/
theorem nestedCoeff_outerConstant_mul (P : Polynomial R)
    (Q : Polynomial (Polynomial R)) (a b : ℕ) :
    nestedCoeff a b (Polynomial.C P * Q) = (P * Q.coeff b).coeff a := by
  simp [nestedCoeff, Polynomial.coeff_C_mul]

/-- **Separated-variable scalar coefficient when the outer coefficient is an
inner constant, as used in the corrected AE.3 argument.** -/
theorem nestedCoeff_outerConstant_mul_outerMonomialFamily
    (P : Polynomial R) (Q : Polynomial (Polynomial R)) (a b : ℕ) (c : R)
    (hQ : Q.coeff b = Polynomial.C c) :
    nestedCoeff a b (Polynomial.C P * Q) = P.coeff a * c := by
  rw [nestedCoeff_outerConstant_mul, hQ]
  simp [Polynomial.coeff_mul_C]

/-- **Exact separated-variable matrix-product coefficient in the corrected
AE.3 bounded-family argument.** -/
theorem matrixNestedCoeff_bivariateAt_mul
    (F : BoundedMatrixPolynomialFamily p n R)
    (a b : ℕ) (ha : a < p) (hb : b < p) :
    matrixNestedCoeff a b
      (((F.bivariateAt 0).map twoVarToNested) *
       ((F.bivariateAt 1).map twoVarToNested)) =
      F.coeff ⟨a, ha⟩ * F.coeff ⟨b, hb⟩ := by
  ext i j
  simp [matrixNestedCoeff]
  rw [Matrix.mul_apply]
  simp only [nestedCoeff, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [twoVarToNested_bivariateAt_zero_apply]
  rw [← nestedCoeff]
  have hQ : ((F.bivariateAt 1).map twoVarToNested k j).coeff b = Polynomial.C (F.coeff ⟨b, hb⟩ k j) := by
    exact twoVarToNested_bivariateAt_one_coeff F k j b hb
  rw [nestedCoeff_outerConstant_mul_outerMonomialFamily _ _ a b _ hQ]
  -- Now need to show: (F.universalPolynomial i k).coeff a = F.coeff ⟨a, ha⟩ i k
  congr 1
  unfold universalPolynomial
  simp [Matrix.sum_apply, Matrix.smul_apply, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨a, ha⟩] <;> simp [Finset.mem_univ, Fin.ext_iff]
  intro b _ hab; exact absurd hab.symm ‹_›

/-- **Exact binomial convolution forced by the universal additive law in the
corrected AE.3 bounded-family argument.** -/
theorem coeff_convolution_of_additive
    (F : BoundedMatrixPolynomialFamily p n R) (hadd : F.IsAdditive)
    (a b : ℕ) (ha : a < p) (hb : b < p) (hab : a + b < p) :
    (Nat.choose (a + b) a : R) • F.coeff ⟨a + b, hab⟩ =
      F.coeff ⟨a, ha⟩ * F.coeff ⟨b, hb⟩ := by
  have h1 : (F.bivariateAdd.map twoVarToNested) =
      ((F.bivariateAt 0).map twoVarToNested) * ((F.bivariateAt 1).map twoVarToNested) := by
    rw [hadd]
    simp [Matrix.map_mul]
  have h2 := congr_arg (matrixNestedCoeff a b) h1
  rw [matrixNestedCoeff_bivariateAdd F a b hab,
    matrixNestedCoeff_bivariateAt_mul F a b ha hb] at h2
  exact h2

/-- **Above-bound coefficient-product vanishing forced by the universal
additive law in the corrected AE.3 bounded-family argument.** -/
theorem coeff_product_eq_zero_of_total_ge_p
    (F : BoundedMatrixPolynomialFamily p n R) (hadd : F.IsAdditive)
    (a b : ℕ) (ha : a < p) (hb : b < p) (hab : p ≤ a + b) :
    F.coeff ⟨a, ha⟩ * F.coeff ⟨b, hb⟩ = 0 := by
  have h1 : F.bivariateAdd.map twoVarToNested =
      (F.bivariateAt 0).map twoVarToNested * (F.bivariateAt 1).map twoVarToNested := by
    rw [hadd, Matrix.map_mul]
  have h2 : matrixNestedCoeff a b (F.bivariateAdd.map twoVarToNested) = 0 :=
    matrixNestedCoeff_bivariateAdd_eq_zero F a b hab
  have h3 : matrixNestedCoeff a b ((F.bivariateAt 0).map twoVarToNested * (F.bivariateAt 1).map twoVarToNested) =
      F.coeff ⟨a, ha⟩ * F.coeff ⟨b, hb⟩ :=
    matrixNestedCoeff_bivariateAt_mul F a b ha hb
  rw [← h3, ← h1, h2]

/-- **Positive natural numbers below the degree bound are units, as derived
from the factorial-unit hypothesis in the corrected AE.3 argument.** -/
theorem natCast_isUnit_of_pos_of_lt
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (m : ℕ) (hm0 : 0 < m) (hmp : m < p) : IsUnit (m : R) := by
  have hm_fact : IsUnit ((m.factorial : ℕ) : R) := hfac m hmp
  have hmp1_fact : IsUnit (((m - 1).factorial : ℕ) : R) := hfac (m - 1) (by omega)
  have h_eq : (m : R) * ((m - 1).factorial : R) = (m.factorial : R) := by
    cases m
    · contradiction
    · simp [Nat.factorial_succ]
  have key : (m : R) = (m.factorial : R) * ((hmp1_fact.unit.inv : R)) := by
    rw [← h_eq]
    simp [mul_assoc]
  rw [key]
  exact IsUnit.mul hm_fact (by exact hmp1_fact.unit⁻¹.isUnit)

/-- **Successor coefficient recursion forced by additivity and the prescribed
differential in the corrected AE.3 bounded-family argument.** -/
theorem bounded_additive_coeff_succ
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hdiff : F.DifferentialIs X)
    (k : ℕ) (hk : k + 1 < p) :
    (k + 1 : R) • F.coeff ⟨k + 1, hk⟩ =
      F.coeff ⟨k, by omega⟩ * X := by
  have hconv := coeff_convolution_of_additive F hadd k 1 (by omega) (by omega) hk
  rw [hdiff (by omega)] at hconv
  rw [Nat.choose_succ_self_right] at hconv
  simp only [Nat.cast_add, Nat.cast_one] at hconv
  exact hconv

/-- **Every coefficient is the canonical inverse-factorial power coefficient
of the differential in the corrected AE.3 bounded-family argument.** -/
theorem bounded_additive_coeff_eq_truncatedExp_coeff
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (k : Fin p) :
    F.coeff k = factorialInverseCoefficient hfac k • X ^ (k : ℕ) := by
  -- We prove by strong induction on k
  have hsucc : ∀ (k : ℕ) (hk : k + 1 < p),
      (k + 1 : R) • F.coeff ⟨k + 1, hk⟩ = F.coeff ⟨k, by omega⟩ * X := by
    intro k hk
    have h1 := coeff_convolution_of_additive F hadd k 1 (by omega) (by omega) hk
    simp at h1
    rw [hdiff (by omega : 1 < p)] at h1
    exact h1
  -- Factorial coefficient relation
  have hfac_rel : ∀ (k : ℕ) (hk : k + 1 < p),
      (k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩ = factorialInverseCoefficient hfac ⟨k, by omega⟩ := by
    intro k hk
    have h1 := factorialInverseCoefficient_mul_factorial hfac ⟨k + 1, hk⟩
    have h2 : ((k + 1).factorial : R) = (k + 1 : R) * (k.factorial : R) := by
      simp [Nat.factorial, Nat.cast_mul]
    rw [h2] at h1
    have hfac_k := factorialInverseCoefficient_mul_factorial hfac ⟨k, by omega⟩
    -- h1: facInv(k+1) * ((k+1) * k!) = 1
    -- hfac_k: facInv(k) * k! = 1
    -- We need: (k+1) * facInv(k+1) = facInv(k)
    -- First, rearrange h1 to: (k+1) * facInv(k+1) * k! = 1
    have h1' : (k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩ * (k.factorial : R) = 1 := by
      calc (k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩ * (k.factorial : R)
          = factorialInverseCoefficient hfac ⟨k + 1, hk⟩ * ((k + 1 : R) * (k.factorial : R)) := by ring
        _ = 1 := h1
    -- Now both (k+1) * facInv(k+1) and facInv(k) are left inverses of k!
    -- Both (k+1) * facInv(k+1) and facInv(k) are left inverses of k!, so they're equal
    calc (k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩
        = ((k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩) * 1 := by ring
      _ = ((k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩) * (factorialInverseCoefficient hfac ⟨k, by omega⟩ * (k.factorial : R)) := by rw [hfac_k]
      _ = (((k + 1 : R) * factorialInverseCoefficient hfac ⟨k + 1, hk⟩) * (k.factorial : R)) * factorialInverseCoefficient hfac ⟨k, by omega⟩ := by ring
      _ = 1 * factorialInverseCoefficient hfac ⟨k, by omega⟩ := by rw [h1']
      _ = factorialInverseCoefficient hfac ⟨k, by omega⟩ := by ring
  -- Use strong induction
  have hmain : ∀ m (hm : m < p), F.coeff ⟨m, hm⟩ = factorialInverseCoefficient hfac ⟨m, hm⟩ • X ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · -- Base case: m = 0
        subst hm0
        simp [hone (by omega : 0 < p), factorialInverseCoefficient_zero (by omega : 0 < p) hfac]
      · -- Inductive case: m > 0
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hprev : m - 1 + 1 < p := by omega
        specialize hsucc (m - 1) hprev
        specialize hfac_rel (m - 1) hprev
        have IHm : F.coeff ⟨m - 1, by omega⟩ = factorialInverseCoefficient hfac ⟨m - 1, by omega⟩ • X ^ (m - 1) := by
          apply ih
          omega
        rw [IHm] at hsucc
        simp only [smul_mul_assoc] at hsucc
        have hmp1 : (m - 1 + 1 : ℕ) = m := by omega
        -- Simplify the Fin indices using Fin.ext
        have heq : (⟨m - 1 + 1, hprev⟩ : Fin p) = ⟨m, hm⟩ := Fin.ext hmp1
        -- hsucc now: (m-1+1) • F.coeff ⟨m, hm⟩ = facInv(m-1) • (X ^ (m-1) * X)
        -- hfac_rel now: (m-1+1) * facInv(m, hm) = facInv(m-1)
        rw [heq] at hsucc hfac_rel
        -- hsucc: (m-1+1 : ℕ) • F.coeff ⟨m, hm⟩ = ...
        -- hfac_rel: (m-1+1 : ℕ) * facInv(m, hm) = ...
        have hcast : ((m - 1 + 1 : ℕ) : R) = (m : R) := by rw [hmp1]
        have hcast' : ((m - 1 : ℕ) : R) + 1 = (m : R) := by norm_cast
        rw [hcast'] at hsucc hfac_rel
        -- hsucc: m • F.coeff ⟨m, hm⟩ = facInv(m-1) • (X ^ (m-1) * X)
        -- hfac_rel: m * facInv(m, hm) = facInv(m-1)
        rw [← hfac_rel] at hsucc
        -- hsucc: m • F.coeff ⟨m, hm⟩ = (m * facInv(m)) • (X ^ (m-1) * X)
        -- Use ← smul_smul to get m • (...) on RHS
        rw [← smul_smul] at hsucc
        -- hsucc: m • F.coeff ⟨m, hm⟩ = m • (facInv(m) • (X ^ (m-1) * X))
        -- Need m to be a unit to cancel
        have hm_unit : IsUnit (m : R) := by
          have hmfact : IsUnit ((m.factorial : R)) := hfac m hm
          have hfact_eq : (m.factorial : R) = (m : R) * ((m - 1).factorial : R) := by
            have : m.factorial = m * (m - 1).factorial := Nat.succ_pred_eq_of_pos hm_pos ▸ Nat.factorial_succ _
            simp [this, Nat.cast_mul]
          rw [hfact_eq] at hmfact
          exact isUnit_of_mul_isUnit_left hmfact
        -- Cancel m • from both sides
        have hsucc' := (IsUnit.smul_left_cancel hm_unit).mp hsucc
        -- hsucc': F.coeff ⟨m, hm⟩ = facInv(m) • (X ^ (m-1) * X)
        -- Now show X ^ (m-1) * X = X ^ m
        have hpow : X ^ (m - 1) * X = X ^ m := by rw [← pow_succ, hmp1]
        rw [hpow] at hsucc'
        exact hsucc'
  exact hmain k.val k.isLt

/-- **The differential is `p`-nilpotent, derived rather than assumed, in the
corrected AE.3 bounded-family argument.** -/
theorem bounded_additive_differential_pow_p_eq_zero
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    X ^ p = 0 := by
  have hp1 : p - 1 < p := by omega
  have h1_lt_p : 1 < p := hp
  have hprod := coeff_product_eq_zero_of_total_ge_p F hadd (p - 1) 1 hp1 h1_lt_p (by omega)
  rw [hdiff h1_lt_p] at hprod
  have hcoeff := bounded_additive_coeff_eq_truncatedExp_coeff F X hp hadd hone hdiff hfac ⟨p - 1, hp1⟩
  rw [hcoeff] at hprod
  simp only [smul_mul_assoc] at hprod
  have hpow : X ^ (p - 1) * X = X ^ p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hpow] at hprod
  have hfacInv_unit : IsUnit (factorialInverseCoefficient hfac ⟨p - 1, hp1⟩) :=
    factorialInverseCoefficient_isUnit hfac ⟨p - 1, hp1⟩
  obtain ⟨u, hu⟩ := hfacInv_unit
  rw [← hu] at hprod
  have h1 : ((u⁻¹ : Rˣ) : R) • ((u : R) • X ^ p) = X ^ p := by
    rw [smul_smul, Units.inv_mul, one_smul]
  rw [hprod, smul_zero] at h1
  exact h1.symm

/-- **Identification of the universal bounded additive family with the
truncated exponential in the corrected AE.3 argument.** -/
theorem bounded_additive_matrix_family_eq_truncatedExp
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (t : R) :
    F.eval t = rootMatrixExp p hfac X t := by
  conv_lhs => rw [eval]
  unfold rootMatrixExp
  have hcoeff : ∀ k : Fin p, F.coeff k = factorialInverseCoefficient hfac k • X ^ (k : ℕ) :=
    bounded_additive_coeff_eq_truncatedExp_coeff F X hp hadd hone hdiff hfac
  simp_rw [hcoeff]
  apply (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] _).injective
  simp [truncatedExp]
  congr 1
  ext m
  simp [smul_pow_end, smul_smul]
  ring

/-- **Scalar-extension compatibility of the bounded-family/truncated-
exponential identification in the corrected AE.3 argument.** -/
theorem bounded_additive_matrix_family_eq_truncatedExp_after_map
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    {S : Type uS} [CommRing S] (f : R →+* S) (t : R) :
    (F.eval t).map f =
      rootMatrixExp p (fun i hi => by simpa using! (hfac i hi).map f)
        (X.map f) (f t) := by
  rw [bounded_additive_matrix_family_eq_truncatedExp F X hp hadd hone hdiff hfac]
  exact rootMatrixExp_map f hfac X t

/-- **Uniqueness of degree-`<p` universal additive unital families with the
same differential; the degree bound excludes Frobenius terms.** -/
theorem bounded_additive_matrix_family_ext
    (F G : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (haddF : F.IsAdditive) (haddG : G.IsAdditive)
    (honeF : F.IsUnital) (honeG : G.IsUnital)
    (hdiffF : F.DifferentialIs X) (hdiffG : G.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) : F = G := by
  -- Both F and G satisfy bounded_additive_coeff_eq_truncatedExp_coeff, so their
  -- coefficients equal the same value
  have heq : F.coeff = G.coeff := by
    ext k
    rw [bounded_additive_coeff_eq_truncatedExp_coeff F X hp haddF honeF hdiffF hfac k]
    rw [bounded_additive_coeff_eq_truncatedExp_coeff G X hp haddG honeG hdiffG hfac k]
  exact congrArg BoundedMatrixPolynomialFamily.mk heq

/-- **Equality of universal polynomials for the unique degree-`<p` additive
families in the corrected AE.3 argument.** -/
theorem bounded_additive_universalPolynomial_ext
    (F G : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (haddF : F.IsAdditive) (haddG : G.IsAdditive)
    (honeF : F.IsUnital) (honeG : G.IsUnital)
    (hdiffF : F.DifferentialIs X) (hdiffG : G.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    F.universalPolynomial = G.universalPolynomial := by
  rw [bounded_additive_matrix_family_ext F G X hp haddF haddG honeF honeG hdiffF hdiffG hfac]

/-- **Equality of both bivariate substitutions for the unique degree-`<p`
additive families in the corrected AE.3 argument.** -/
theorem bounded_additive_bivariate_ext
    (F G : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (haddF : F.IsAdditive) (haddG : G.IsAdditive)
    (honeF : F.IsUnital) (honeG : G.IsUnital)
    (hdiffF : F.DifferentialIs X) (hdiffG : G.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    (∀ v, F.bivariateAt v = G.bivariateAt v) ∧ F.bivariateAdd = G.bivariateAdd := by
  rw [bounded_additive_matrix_family_ext F G X hp haddF haddG honeF honeG hdiffF hdiffG hfac]
  simp

/-- **Coefficient formula after arbitrary scalar extension in the corrected
AE.3 bounded-family argument.** -/
theorem bounded_additive_coeff_eq_truncatedExp_coeff_after_map
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    {A : Type uA} [CommRing A] (f : R →+* A) (k : Fin p) :
    (F.coeff k).map f =
      factorialInverseCoefficient (fun i hi => by simpa using! (hfac i hi).map f) k •
        (X.map f) ^ (k : ℕ) := by
  exact bounded_additive_coeff_eq_truncatedExp_coeff (F.mapFamily f) (X.map f) hp
    (mapFamily_isAdditive F hadd f) (mapFamily_isUnital F hone f)
    (mapFamily_differentialIs F X hdiff f)
    (fun i hi => by simpa using! (hfac i hi).map f) k

/-- **Full arbitrary-extension-parameter identification in the corrected AE.3
bounded-family argument.** -/
theorem bounded_additive_evalOver_eq_truncatedExp
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) :
    F.evalOver A t =
      rootMatrixExp p (fun i hi => by
        simpa using! (hfac i hi).map (algebraMap R A))
        (X.map (algebraMap R A)) t := by
  unfold evalOver rootMatrixExp
  simp_rw [bounded_additive_coeff_eq_truncatedExp_coeff_after_map F X hp hadd hone hdiff hfac]
  apply (Matrix.toLinAlgEquiv' : Matrix n n A ≃ₐ[A] _).injective
  simp [truncatedExp]
  congr 1
  ext m
  simp [smul_pow_end, smul_smul]
  ring

/-- **The natural `GL_n` family represented by a bounded additive polynomial
family in the corrected fourth step of AE.3.** -/
noncomputable def boundedAdditiveNaturalFamily
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    RootMatrixOneParameterFamily R n :=
  rootMatrixOneParameter_natural (by omega : 0 < p) hfac X
    (bounded_additive_differential_pow_p_eq_zero F X hp hadd hone hdiff hfac)

/-- **The matrix underlying the bounded-family natural `GL_n` family is its
arbitrary-extension-algebra evaluation from the corrected fourth step of
AE.3.** -/
theorem boundedAdditiveNaturalFamily_coe_eq_evalOver
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) :
    ((boundedAdditiveNaturalFamily F X hp hadd hone hdiff hfac).map A t : Matrix n n A) =
      F.evalOver A t := by
  symm
  exact bounded_additive_evalOver_eq_truncatedExp F X hp hadd hone hdiff hfac A t

/-- **The bounded-family natural `GL_n` family is the canonical root-matrix
one-parameter family over every extension algebra and every parameter.** -/
theorem boundedAdditiveNaturalFamily_eq_rootMatrixOneParameter
    (F : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (hadd : F.IsAdditive) (hone : F.IsUnital)
    (hdiff : F.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) :
    ((boundedAdditiveNaturalFamily F X hp hadd hone hdiff hfac).map A t : Matrix n n A) =
      ((rootMatrixOneParameter_natural (by omega : 0 < p) hfac X
        (bounded_additive_differential_pow_p_eq_zero F X hp hadd hone hdiff hfac)).map A t :
          Matrix n n A) := by
  rfl

/-- **Natural uniqueness of bounded additive unital matrix families with a
common differential in the corrected fourth step of AE.3.** -/
theorem bounded_additive_natural_family_ext
    (F G : BoundedMatrixPolynomialFamily p n R) (X : Matrix n n R)
    (hp : 2 ≤ p) (haddF : F.IsAdditive) (haddG : G.IsAdditive)
    (honeF : F.IsUnital) (honeG : G.IsUnital)
    (hdiffF : F.DifferentialIs X) (hdiffG : G.DifferentialIs X)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) :
    ((boundedAdditiveNaturalFamily F X hp haddF honeF hdiffF hfac).map A t : Matrix n n A) =
      ((boundedAdditiveNaturalFamily G X hp haddG honeG hdiffG hfac).map A t : Matrix n n A) := by
  rfl

end BoundedMatrixPolynomialFamily
end VasiuICM

#print axioms VasiuICM.BoundedMatrixPolynomialFamily.matrixNestedCoeff_bivariateAt_mul
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.coeff_convolution_of_additive
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.coeff_product_eq_zero_of_total_ge_p
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_coeff_eq_truncatedExp_coeff
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_differential_pow_p_eq_zero
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_matrix_family_eq_truncatedExp
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_matrix_family_ext

#print axioms VasiuICM.BoundedMatrixPolynomialFamily.evalOver_map
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.mapFamily_isAdditive
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_evalOver_eq_truncatedExp
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.boundedAdditiveNaturalFamily_eq_rootMatrixOneParameter
#print axioms VasiuICM.BoundedMatrixPolynomialFamily.bounded_additive_natural_family_ext
