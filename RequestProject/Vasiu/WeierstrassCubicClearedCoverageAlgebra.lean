import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.AlgebraicGeometry.Cover.Open

/-! # Coverage of the actual affine-pair square under ellipticity

The four actual chart generators span the unit ideal when the discriminant is
a unit. The base ring remains an arbitrary commutative ring, including the zero
ring. Only a maximal-ideal quotient used inside the proof is made into a field.

All polynomial normalization is over abstract rings. The specialization uses
the checked `clearedAdditionCoordinates_eq_polynomialTriple` bridge, and does
not unfold the tensor-product ring or any localization construction.

This establishes coverage of `Spec (SecantPairRing W)`. It makes no claim about
input-infinity points in the projective square or about group laws.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open scoped Polynomial.Bivariate

section Polynomial

variable {R K : Type*} [CommRing R] [CommRing K]

private theorem clearedPolynomial_Y_map_of_denominator_zero
    (f : R →+* K) (a₁ a₂ a₃ x₁ x₂ y₁ d q : R) (hd : f d = 0) :
    f (clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 1) = -(f q) ^ 3 := by
  change f (-(q + a₁ * d) * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2) +
    (q * x₁ - d * y₁ - a₃ * d) * d ^ 2) = _
  simp only [map_add, map_neg, map_mul, map_sub, map_pow, hd]
  ring

end Polynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Specializing the Y entry at a vanishing denominator gives the negative cube
of the mapped numerator. The coordinate constructor is used through its public
polynomial bridge. -/
theorem clearedAdditionCoordinates_Y_map_of_denominator_zero
    {K : Type*} [CommRing K] (f : SecantPairRing W →+* K)
    (d q : SecantPairRing W) (hd : f d = 0) :
    f (clearedAdditionCoordinates W d q 1) = -(f q) ^ 3 := by
  rw [clearedAdditionCoordinates_eq_polynomialTriple W d q]
  exact clearedPolynomial_Y_map_of_denominator_zero f _ _ _ _ _ _ d q hd

-- The accepted source has three private copies of this quotient-equation
-- argument. This public version does not refer to private declaration names.
/-- Every ring-valued point of the actual affine coordinate ring satisfies the
mapped affine equation. -/
theorem affineCoordinateRing_equation_map {K : Type*} [CommRing K]
    (f : AffineCoordinateRing W →+* K) :
    (W.map (f.comp (algebraMap A (AffineCoordinateRing W)))).toAffine.Equation
      (f (affineX W)) (f (affineY W)) := by
  have he : Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
        (f (affineX W))) (f (affineY W)) =
      f.comp (affineQuotientMap W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] <;> rfl
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, affineX]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, affineY]
  change (W.map _).toAffine.polynomial.evalEval _ _ = 0
  rw [WeierstrassCurve.Affine.map_polynomial, ← Polynomial.eval₂_eval₂RingHom_apply]
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
      (f (affineX W))) (f (affineY W))) W.toAffine.polynomial = 0
  rw [he]
  have hq : affineQuotientMap W W.toAffine.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change f (affineQuotientMap W W.toAffine.polynomial) = 0
  rw [hq, map_zero]

/-- The first point in any mapped affine pair satisfies the mapped curve
equation, without any injectivity hypothesis on the ring map. -/
theorem affinePairLeft_equation_map {K : Type*} [CommRing K]
    (f : SecantPairRing W →+* K) :
    (W.map (f.comp (algebraMap A (SecantPairRing W)))).toAffine.Equation
      (f (tangentPairLeft W (affineX W))) (f (tangentPairLeft W (affineY W))) := by
  have hl : (f.comp (tangentPairLeft W)).comp (algebraMap A (AffineCoordinateRing W)) =
      f.comp (algebraMap A (SecantPairRing W)) := by
    ext a
    simp only [RingHom.comp_apply, tangentPairLeft_base]
  have h := affineCoordinateRing_equation_map W (f.comp (tangentPairLeft W))
  rw [hl] at h
  exact h

/-- In every field-valued affine pair on an elliptic Weierstrass curve, at least
one of the four actual chart generators is nonzero. -/
theorem clearedAdditionGenerators_not_all_zero [W.IsElliptic]
    {K : Type*} [Field K] (f : SecantPairRing W →+* K)
    (hd : f (secantDifference W) = 0)
    (he : f (tangentDenominator W) = 0)
    (hsy : f (clearedSecantCoordinates W 1) = 0)
    (hty : f (clearedTangentCoordinates W 1) = 0) : False := by
  have hx : f (tangentPairLeft W (affineX W)) =
      f (tangentPairRight W (affineX W)) := by
    apply sub_eq_zero.mp
    change f (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) = 0 at hd
    simpa only [RingHom.map_sub (α := SecantPairRing W) (β := K) f] using! hd
  have hq : f (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    apply neg_eq_zero.mp
    change f (clearedAdditionCoordinates W (secantDifference W)
      (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) 1) = 0 at hsy
    rw [clearedAdditionCoordinates_Y_map_of_denominator_zero W f _ _ hd] at hsy
    exact hsy
  have hy : f (tangentPairLeft W (affineY W)) =
      f (tangentPairRight W (affineY W)) := by
    apply sub_eq_zero.mp
    simpa only [RingHom.map_sub (α := SecantPairRing W) (β := K) f] using! hq
  have hn : f (tangentNumerator W) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    apply neg_eq_zero.mp
    change f (clearedAdditionCoordinates W (tangentDenominator W) (tangentNumerator W) 1) = 0 at hty
    rw [clearedAdditionCoordinates_Y_map_of_denominator_zero W f _ _ he] at hty
    exact hty
  have hY : 2 * f (tangentPairLeft W (affineY W)) +
      f (algebraMap A (SecantPairRing W) W.a₁) * f (tangentPairLeft W (affineX W)) +
      f (algebraMap A (SecantPairRing W) W.a₃) = 0 := by
    have he' := he
    simp only [tangentDenominator,
      RingHom.map_add (α := SecantPairRing W) (β := K) f,
      RingHom.map_mul (α := SecantPairRing W) (β := K) f] at he'
    rw [← hx, ← hy] at he'
    linear_combination he'
  have hX : f (algebraMap A (SecantPairRing W) W.a₁) *
      f (tangentPairLeft W (affineY W)) -
      (3 * f (tangentPairLeft W (affineX W)) ^ 2 +
        2 * f (algebraMap A (SecantPairRing W) W.a₂) *
          f (tangentPairLeft W (affineX W)) +
        f (algebraMap A (SecantPairRing W) W.a₄)) = 0 := by
    have hn' := hn
    simp only [tangentNumerator,
      RingHom.map_add (α := SecantPairRing W) (β := K) f,
      RingHom.map_sub (α := SecantPairRing W) (β := K) f,
      RingHom.map_mul (α := SecantPairRing W) (β := K) f,
      RingHom.map_pow (α := SecantPairRing W) (β := K) f] at hn'
    rw [← hx] at hn'
    linear_combination -hn'
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
    (affinePairLeft_equation_map W f)
  rcases (WeierstrassCurve.Affine.nonsingular_iff' _ _).mp hns with ⟨_, hX' | hY'⟩
  · exact hX' hX
  · exact hY' hY

/-- The four actual addition-chart generators span the unit ideal over every
commutative base ring whose Weierstrass discriminant is a unit. -/
theorem clearedAdditionGenerators_span_eq_top [W.IsElliptic] :
    Ideal.span ({secantDifference W, tangentDenominator W,
      clearedSecantCoordinates W 1, clearedTangentCoordinates W 1} : Set (SecantPairRing W)) = ⊤ := by
  by_contra hproper
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (SecantPairRing W ⧸ M) := Ideal.Quotient.field M
  apply clearedAdditionGenerators_not_all_zero W (Ideal.Quotient.mk M)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))

/-- The actual denominator and Y-coordinate generators, in a fixed order. -/
def clearedAdditionCoverGenerators : Fin 4 → SecantPairRing W :=
  ![secantDifference W, tangentDenominator W,
    clearedSecantCoordinates W 1, clearedTangentCoordinates W 1]

theorem clearedAdditionCoverGenerators_span_range [W.IsElliptic] :
    Ideal.span (Set.range (clearedAdditionCoverGenerators W)) = ⊤ := by
  simpa only [clearedAdditionCoverGenerators, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union] using clearedAdditionGenerators_span_eq_top W

/-- The four principal opens cover the entire actual affine-pair spectrum. -/
theorem clearedAddition_basicOpen_iSup [W.IsElliptic] :
    (⨆ i : Fin 4, PrimeSpectrum.basicOpen (clearedAdditionCoverGenerators W i)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (clearedAdditionCoverGenerators_span_range W)

/-- An actual four-member affine open cover of the actual affine-pair scheme.
Its members are precisely the localizations used for the two denominator
charts and the two cleared-Y charts. -/
def clearedAdditionAffinePairCover [W.IsElliptic] :
    (AlgebraicGeometry.Spec (CommRingCat.of (SecantPairRing W))).AffineOpenCover :=
  AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (SecantPairRing W))
    (clearedAdditionCoverGenerators W) (clearedAdditionCoverGenerators_span_range W)

end VasiuICM.WeierstrassCubic
