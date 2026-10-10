import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltrationFinite
import RequestProject.Vasiu.WeierstrassCubicAffinePolynomialPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The pole bound of an original affine polynomial pair

The original quotient's unique p(x)+q(x)y normal form is a finite sum with
distinct weights 2*i and 2*j+3. The actual origin calculation therefore
detects every nonzero coefficient and gives the exact coefficient criterion
for its pole bound over an arbitrary commutative coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial WeierstrassCubicYChart
open scoped BigOperators
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem affineQuotientMap_C_C (a : A) :
    affineQuotientMap W (C (C a)) = algebraMap A (AffineCoordinateRing W) a := by
  have h := (Ideal.Quotient.mkₐ A (affineIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using h

theorem affineQuotientMap_C_eq_sum (p : A[X]) :
    affineQuotientMap W (C p) =
      ∑ k ∈ p.support, algebraMap A (AffineCoordinateRing W) (p.coeff k) *
        affineX W ^ k := by
  classical
  calc
    affineQuotientMap W (C p) =
        affineQuotientMap W (C (p.sum fun k a => C a * X ^ k)) := by
      rw [sum_C_mul_X_pow_eq]
    _ = _ := by
      rw [Polynomial.sum_def,
        originPoleMap_sum (C : A[X] →+* A[X][X]),
        originPoleMap_sum (affineQuotientMap W)]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, map_pow, map_mul, map_pow, affineQuotientMap_C_C]
      rfl

def affinePairPoleXExponent : ℕ ⊕ ℕ → ℕ := Sum.elim id id

def affinePairPoleYExponent : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def affinePairPoleCoefficient (p q : A[X]) : ℕ ⊕ ℕ → A :=
  Sum.elim p.coeff q.coeff

theorem affinePairPoleWeight_injective :
    Function.Injective (fun k =>
      2 * affinePairPoleXExponent k + 3 * affinePairPoleYExponent k) := by
  intro k l h
  cases k <;> cases l <;>
    dsimp only [affinePairPoleXExponent, affinePairPoleYExponent, Sum.elim, id] at h
  all_goals
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
    omega

/-- Expand the actual quotient normal form using precisely its nonzero
polynomial coefficients; there is no assumed pole-filtration decomposition. -/
theorem affinePolynomialPair_eq_poleSum (p q : A[X]) :
    affinePolynomialPair W p q =
      ∑ k ∈ p.support.disjSum q.support,
        algebraMap A (AffineCoordinateRing W) (affinePairPoleCoefficient p q k) *
          affinePoleMonomial W (affinePairPoleXExponent k) (affinePairPoleYExponent k) := by
  classical
  rw [affinePolynomialPair_eq, affineQuotientMap_C_eq_sum,
    affineQuotientMap_C_eq_sum, Finset.sum_disjSum, Finset.sum_mul]
  simp only [affinePairPoleCoefficient, affinePairPoleXExponent,
    affinePairPoleYExponent, Sum.elim_inl, Sum.elim_inr, id_eq,
    affinePoleMonomial, pow_zero, pow_one, mul_one]
  apply congrArg (fun z : AffineCoordinateRing W =>
    (∑ k ∈ p.support, algebraMap A (AffineCoordinateRing W) (p.coeff k) *
      affineX W ^ k) + z)
  apply Finset.sum_congr rfl
  intro k _
  exact mul_assoc (algebraMap A (AffineCoordinateRing W) (q.coeff k))
    (affineX W ^ k) (affineY W)

theorem affinePolynomialPair_hasOriginPoleAtMost_iff (p q : A[X]) (n : ℕ) :
    HasOriginPoleAtMost W (affinePolynomialPair W p q) n ↔
      (∀ k, p.coeff k ≠ 0 → 2 * k ≤ n) ∧
      (∀ k, q.coeff k ≠ 0 → 2 * k + 3 ≤ n) := by
  classical
  have hc : ∀ k ∈ p.support.disjSum q.support,
      affinePairPoleCoefficient p q k ≠ 0 := by
    intro k hk
    cases k with
    | inl k =>
        exact Polynomial.mem_support_iff.mp (Finset.inl_mem_disjSum.mp hk)
    | inr k =>
        exact Polynomial.mem_support_iff.mp (Finset.inr_mem_disjSum.mp hk)
  have hi : ∀ k ∈ p.support.disjSum q.support,
      ∀ l ∈ p.support.disjSum q.support,
      2 * affinePairPoleXExponent k + 3 * affinePairPoleYExponent k =
        2 * affinePairPoleXExponent l + 3 * affinePairPoleYExponent l → k = l := by
    intro k _ l _ h
    exact affinePairPoleWeight_injective h
  rw [affinePolynomialPair_eq_poleSum,
    affinePoleFinite_hasOriginPoleAtMost_iff W _ _ _ _ hc hi n]
  constructor
  · intro h
    constructor
    · intro k hk
      have hh := h (Sum.inl k) (Finset.inl_mem_disjSum.mpr
        (Polynomial.mem_support_iff.mpr hk))
      simpa only [affinePairPoleXExponent, affinePairPoleYExponent,
        Sum.elim_inl, id_eq, mul_zero, add_zero] using hh
    · intro k hk
      have hh := h (Sum.inr k) (Finset.inr_mem_disjSum.mpr
        (Polynomial.mem_support_iff.mpr hk))
      simpa only [affinePairPoleXExponent, affinePairPoleYExponent,
        Sum.elim_inr, id_eq, mul_one] using hh
  · rintro ⟨hp, hq⟩ k hk
    cases k with
    | inl k =>
        simpa only [affinePairPoleXExponent, affinePairPoleYExponent,
          Sum.elim_inl, id_eq, mul_zero, add_zero] using
          hp k (Polynomial.mem_support_iff.mp (Finset.inl_mem_disjSum.mp hk))
    | inr k =>
        simpa only [affinePairPoleXExponent, affinePairPoleYExponent,
          Sum.elim_inr, id_eq, mul_one] using
          hq k (Polynomial.mem_support_iff.mp (Finset.inr_mem_disjSum.mp hk))

end VasiuICM.WeierstrassCubic
