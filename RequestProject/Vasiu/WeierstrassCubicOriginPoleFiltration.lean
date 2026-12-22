import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltrationPolynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # The actual pole filtrations in degrees two and three

Over every commutative coefficient ring, the original affine functions
extending after multiplication by U^2 are exactly a+b*x. Those extending
after multiplication by U^3 are exactly a+b*x+c*y. Necessity comes from
the original quotient's polynomial normal form and the actual origin's
augmentation, so nilpotent and zero-divisor coefficients are retained.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem affinePolynomialPair_hasOriginPoleAtMost_two_iff (p q : A[X]) :
    HasOriginPoleAtMost W (affinePolynomialPair W p q) 2 ↔
      p.natDegree ≤ 1 ∧ q = 0 := by
  rw [affinePolynomialPair_hasOriginPoleAtMost_iff]
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_contra h
      have := hp k h
      omega
    · apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      by_contra h
      have := hq k h
      omega
  · rintro ⟨hp, hq⟩
    constructor
    · intro k hk
      have := (Polynomial.le_natDegree_of_ne_zero hk).trans hp
      omega
    · intro k hk
      exact False.elim (hk (by rw [hq, Polynomial.coeff_zero]))

theorem affinePolynomialPair_hasOriginPoleAtMost_three_iff (p q : A[X]) :
    HasOriginPoleAtMost W (affinePolynomialPair W p q) 3 ↔
      p.natDegree ≤ 1 ∧ q.natDegree ≤ 0 := by
  rw [affinePolynomialPair_hasOriginPoleAtMost_iff]
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_contra h
      have := hp k h
      omega
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_contra h
      have := hq k h
      omega
  · rintro ⟨hp, hq⟩
    constructor
    · intro k hk
      have := (Polynomial.le_natDegree_of_ne_zero hk).trans hp
      omega
    · intro k hk
      have := (Polynomial.le_natDegree_of_ne_zero hk).trans hq
      omega

theorem affinePolynomialPair_linear (a b c : A) :
    affinePolynomialPair W (C a + C b * X) (C c) =
      algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W +
        algebraMap A (AffineCoordinateRing W) c * affineY W := by
  simp only [affinePolynomialPair_eq, map_add, map_mul, affineQuotientMap_C_C, affineX]

theorem affinePolynomialPair_linear_zero (a b : A) :
    affinePolynomialPair W (C a + C b * X) 0 =
      algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W := by
  have h := affinePolynomialPair_linear W a b (0 : A)
  simp only [map_zero] at h
  have hzero : (0 : AffineCoordinateRing W) * affineY W = 0 :=
    zero_mul (affineY W)
  rw [hzero] at h
  exact h.trans (add_zero _)

theorem base_hasOriginPoleAtMost_zero (a : A) :
    HasOriginPoleAtMost W (algebraMap A (AffineCoordinateRing W) a) 0 := by
  refine ⟨originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a), ?_⟩
  rw [pow_zero, mul_one, puncturedOriginAffine_base]
  rfl

theorem coeff_affineX_hasOriginPoleAtMost_two (b : A) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) b * affineX W) 2 := by
  simpa only [affinePoleMonomial, pow_one, pow_zero, mul_one, mul_zero, add_zero] using!
    coeff_affinePoleMonomial_hasOriginPoleAtMost W b 1 0

theorem coeff_affineY_hasOriginPoleAtMost_three (c : A) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) c * affineY W) 3 := by
  simpa only [affinePoleMonomial, pow_zero, pow_one, one_mul, mul_zero, mul_one, zero_add]
    using coeff_affinePoleMonomial_hasOriginPoleAtMost W c 0 1

/-- The degree-two pole filtration consists exactly of constants and original x. -/
theorem hasOriginPoleAtMost_two_iff (f : AffineCoordinateRing W) :
    HasOriginPoleAtMost W f 2 ↔ ∃ a b : A,
      f = algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W := by
  constructor
  · intro hf
    obtain ⟨⟨p, q⟩, hpq⟩ := exists_affinePolynomialPair W f
    have hh : HasOriginPoleAtMost W (affinePolynomialPair W p q) 2 := by
      rw [hpq]
      exact hf
    obtain ⟨hp, hq⟩ := (affinePolynomialPair_hasOriginPoleAtMost_two_iff W p q).mp hh
    have hp' : p = C (p.coeff 0) + C (p.coeff 1) * X :=
      (Polynomial.eq_X_add_C_of_natDegree_le_one hp).trans (add_comm _ _)
    refine ⟨p.coeff 0, p.coeff 1, ?_⟩
    exact (hpq.symm.trans (congrArg₂ (affinePolynomialPair W) hp' hq)).trans
      (affinePolynomialPair_linear_zero W _ _)
  · rintro ⟨a, b, rfl⟩
    exact hasOriginPoleAtMost_add W
      (hasOriginPoleAtMost_mono W (base_hasOriginPoleAtMost_zero W a) (by decide))
      (coeff_affineX_hasOriginPoleAtMost_two W b)

/-- The degree-three pole filtration adds precisely the original y coordinate. -/
theorem hasOriginPoleAtMost_three_iff (f : AffineCoordinateRing W) :
    HasOriginPoleAtMost W f 3 ↔ ∃ a b c : A,
      f = algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W +
        algebraMap A (AffineCoordinateRing W) c * affineY W := by
  constructor
  · intro hf
    obtain ⟨⟨p, q⟩, hpq⟩ := exists_affinePolynomialPair W f
    have hh : HasOriginPoleAtMost W (affinePolynomialPair W p q) 3 := by
      rw [hpq]
      exact hf
    obtain ⟨hp, hq⟩ := (affinePolynomialPair_hasOriginPoleAtMost_three_iff W p q).mp hh
    have hp' : p = C (p.coeff 0) + C (p.coeff 1) * X :=
      (Polynomial.eq_X_add_C_of_natDegree_le_one hp).trans (add_comm _ _)
    have hq' : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hq
    refine ⟨p.coeff 0, p.coeff 1, q.coeff 0, ?_⟩
    exact (hpq.symm.trans (congrArg₂ (affinePolynomialPair W) hp' hq')).trans
      (affinePolynomialPair_linear W _ _ _)
  · rintro ⟨a, b, c, rfl⟩
    apply hasOriginPoleAtMost_add W
    · apply hasOriginPoleAtMost_mono W
        ((hasOriginPoleAtMost_two_iff W _).mpr ⟨a, b, rfl⟩)
      decide
    · exact coeff_affineY_hasOriginPoleAtMost_three W c

end VasiuICM.WeierstrassCubic
