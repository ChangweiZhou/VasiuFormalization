import RequestProject.Vasiu.WeierstrassCubicClearedAddition

/-! # Cross minors of the actual cleared addition triples

The algebraic relation `d * n = q * e` makes every cross minor of the
degree-three cleared addition triples vanish. The actual specialization uses
`tangentPair_divided_difference`, with no cancellation or additional geometric
hypothesis. All polynomial normalization occurs over an abstract commutative
ring; the specialization in the affine-pair ring only applies named constants.

The final lemmas record consequences for normalized Y coordinates and for
mixed Y/Z opens. They do not assert compatibility of scheme morphisms, an
intersection universal property, coverage, or a global group law.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

section PolynomialIdentities

variable {R : Type*} [CommRing R]

/-- A public polynomial model of the accepted cleared triple. -/
def clearedAdditionPolynomialTriple (a₁ a₂ a₃ x₁ x₂ y₁ d q : R) : Fin 3 → R :=
  let r := q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2
  ![d * r, -(q + a₁ * d) * r + (q * x₁ - d * y₁ - a₃ * d) * d ^ 2, d ^ 3]

private theorem clearedPolynomial_cross_XY (a₁ a₂ a₃ x₁ x₂ y₁ d q e n : R)
    (h : d * n = q * e) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 0 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 1 =
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 1 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 0 := by
  change
    (d * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2)) *
        (-(n + a₁ * e) * (n ^ 2 + a₁ * n * e - (a₂ + x₁ + x₂) * e ^ 2) +
          (n * x₁ - e * y₁ - a₃ * e) * e ^ 2) =
      (-(q + a₁ * d) * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2) +
          (q * x₁ - d * y₁ - a₃ * d) * d ^ 2) *
        (e * (n ^ 2 + a₁ * n * e - (a₂ + x₁ + x₂) * e ^ 2))
  linear_combination
    (a₁ * (-d * n ^ 2 * q - e * n * q ^ 2) +
      (a₂ + x₁ + x₂) * (d ^ 2 * n ^ 2 + e ^ 2 * q ^ 2) +
      d ^ 2 * e ^ 2 * (a₁ * (y₁ + a₃) -
        (a₂ + x₁ + x₂) ^ 2 - (a₂ + x₁ + x₂) * x₁) +
      d ^ 2 * e * n * (a₁ * (a₂ + x₁ + x₂) + y₁ + a₃) +
      d * e ^ 2 * q * (a₁ * (a₂ + x₁ + x₂) + y₁ + a₃) +
      d * e * n * q * (-a₁ ^ 2 - x₁) - n ^ 2 * q ^ 2) * h

private theorem clearedPolynomial_cross_XZ (a₁ a₂ a₃ x₁ x₂ y₁ d q e n : R)
    (h : d * n = q * e) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 0 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 2 =
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 2 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 0 := by
  change
    (d * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2)) * e ^ 3 =
      d ^ 3 * (e * (n ^ 2 + a₁ * n * e - (a₂ + x₁ + x₂) * e ^ 2))
  linear_combination (-d * e * (d * n + q * e + a₁ * d * e)) * h

private theorem clearedPolynomial_cross_YZ (a₁ a₂ a₃ x₁ x₂ y₁ d q e n : R)
    (h : d * n = q * e) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 1 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 2 =
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 2 *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n 1 := by
  change
    (-(q + a₁ * d) * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2) +
          (q * x₁ - d * y₁ - a₃ * d) * d ^ 2) * e ^ 3 =
      d ^ 3 * (-(n + a₁ * e) * (n ^ 2 + a₁ * n * e - (a₂ + x₁ + x₂) * e ^ 2) +
          (n * x₁ - e * y₁ - a₃ * e) * e ^ 2)
  linear_combination
    ((d * n) ^ 2 + (d * n) * (q * e) + (q * e) ^ 2 +
      2 * a₁ * d * e * (d * n + q * e) +
      (a₁ ^ 2 - (a₂ + x₁ + x₂) - x₁) * d ^ 2 * e ^ 2) * h

/-- Every cross minor vanishes over any commutative ring when the slope pairs
are proportional in the single cross-multiplication sense. -/
theorem clearedAdditionPolynomialTriple_cross (a₁ a₂ a₃ x₁ x₂ y₁ d q e n : R)
    (h : d * n = q * e) (i j : Fin 3) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q i *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n j =
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q j *
        clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ e n i := by
  have hxy := clearedPolynomial_cross_XY a₁ a₂ a₃ x₁ x₂ y₁ d q e n h
  have hxz := clearedPolynomial_cross_XZ a₁ a₂ a₃ x₁ x₂ y₁ d q e n h
  have hyz := clearedPolynomial_cross_YZ a₁ a₂ a₃ x₁ x₂ y₁ d q e n h
  fin_cases i <;> fin_cases j
  · rfl
  · exact hxy
  · exact hxz
  · exact hxy.symm
  · rfl
  · exact hyz
  · exact hxz.symm
  · exact hyz.symm
  · rfl

private theorem clearedCross_difference (x₁ x₂ y₁ y₂ e n : R)
    (h : (y₂ - y₁) * e = (x₂ - x₁) * n) :
    (x₁ - x₂) * n = (y₁ - y₂) * e := by
  linear_combination h

/-- Normalize equal cross products using specified inverses, without division. -/
theorem clearedCross_normalize (a b u v s t : R)
    (h : a * v = u * b) (hs : u * s = 1) (ht : v * t = 1) :
    a * s = b * t := by
  linear_combination s * t * h + b * t * hs - a * s * ht

/-- On a mixed Y/Z open, the opposite denominator and Y coordinate acquire
explicit inverses. Here `a,b` stand for the two Y coordinates. -/
theorem clearedCross_mixed_inverses (a b d e u v : R)
    (h : a * e ^ 3 = d ^ 3 * b) (hu : a * u = 1) (hv : e * v = 1) :
    d * (d ^ 2 * b * u * v ^ 3) = 1 ∧ b * (d ^ 3 * u * v ^ 3) = 1 := by
  have hc : d ^ 3 * b * u * v ^ 3 = 1 := by
    calc
      d ^ 3 * b * u * v ^ 3 = (a * u) * (e * v) ^ 3 := by
        linear_combination -u * v ^ 3 * h
      _ = 1 := by rw [hu, hv]; ring
  constructor
  · calc
      d * (d ^ 2 * b * u * v ^ 3) = d ^ 3 * b * u * v ^ 3 := by ring
      _ = 1 := hc
  · calc
      b * (d ^ 3 * u * v ^ 3) = d ^ 3 * b * u * v ^ 3 := by ring
      _ = 1 := hc

end PolynomialIdentities

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- A stable public bridge to the actual accepted coordinate definition.
This proof is definitional; no coordinate-ring polynomial is normalized. -/
theorem clearedAdditionCoordinates_eq_polynomialTriple (d q : SecantPairRing W) :
    clearedAdditionCoordinates W d q =
      clearedAdditionPolynomialTriple
        (algebraMap A (SecantPairRing W) W.a₁)
        (algebraMap A (SecantPairRing W) W.a₂)
        (algebraMap A (SecantPairRing W) W.a₃)
        (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
        (tangentPairLeft W (affineY W)) d q := rfl

/-- Algebraic compatibility for the actual coordinate constructor. -/
theorem clearedAdditionCoordinates_cross (d q e n : SecantPairRing W)
    (h : d * n = q * e) (i j : Fin 3) :
    clearedAdditionCoordinates W d q i * clearedAdditionCoordinates W e n j =
      clearedAdditionCoordinates W d q j * clearedAdditionCoordinates W e n i := by
  rw [clearedAdditionCoordinates_eq_polynomialTriple W d q,
    clearedAdditionCoordinates_eq_polynomialTriple W e n]
  exact clearedAdditionPolynomialTriple_cross _ _ _ _ _ _ d q e n h i j

/-- The actual secant and tangent slope pairs satisfy the relation required by
the polynomial theorem, by the two intrinsic affine cubic equations. -/
theorem clearedSecantTangent_slope_relation :
    secantDifference W * tangentNumerator W =
      (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) *
        tangentDenominator W := by
  change
    (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) *
        tangentNumerator W =
      (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) *
        tangentDenominator W
  exact clearedCross_difference _ _ _ _ _ _ (tangentPair_divided_difference W)

/-- All cross minors of the two actual cleared triples vanish. No domain,
reducedness, ellipticity, nonvanishing, or coverage hypothesis is used. -/
theorem clearedSecantTangent_cross (i j : Fin 3) :
    clearedSecantCoordinates W i * clearedTangentCoordinates W j =
      clearedSecantCoordinates W j * clearedTangentCoordinates W i :=
  clearedAdditionCoordinates_cross W (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))
    (tangentDenominator W) (tangentNumerator W)
    (clearedSecantTangent_slope_relation W) i j

theorem clearedSecantTangent_cross_XY :
    clearedSecantCoordinates W 0 * clearedTangentCoordinates W 1 =
      clearedSecantCoordinates W 1 * clearedTangentCoordinates W 0 :=
  clearedSecantTangent_cross W 0 1

theorem clearedSecantTangent_cross_XZ :
    clearedSecantCoordinates W 0 * clearedTangentCoordinates W 2 =
      clearedSecantCoordinates W 2 * clearedTangentCoordinates W 0 :=
  clearedSecantTangent_cross W 0 2

theorem clearedSecantTangent_cross_YZ :
    clearedSecantCoordinates W 1 * clearedTangentCoordinates W 2 =
      clearedSecantCoordinates W 2 * clearedTangentCoordinates W 1 :=
  clearedSecantTangent_cross W 1 2

theorem clearedSecantCoordinates_two :
    clearedSecantCoordinates W 2 = secantDifference W ^ 3 := rfl

theorem clearedTangentCoordinates_two :
    clearedTangentCoordinates W 2 = tangentDenominator W ^ 3 := rfl

/-- Cross compatibility survives any ring map out of the actual affine square. -/
theorem clearedSecantTangent_cross_map {R : Type*} [CommRing R]
    (f : SecantPairRing W →+* R) (i j : Fin 3) :
    f (clearedSecantCoordinates W i) * f (clearedTangentCoordinates W j) =
      f (clearedSecantCoordinates W j) * f (clearedTangentCoordinates W i) := by
  simpa only [map_mul] using! congrArg f (clearedSecantTangent_cross W i j)

/-- On every ring over the affine square where both actual Y entries have
specified inverses, every normalized coordinate agrees. In particular this
applies to the product localization defining the Y/Y overlap. -/
theorem clearedSecantTangent_normalized_Y {R : Type*} [CommRing R]
    (f : SecantPairRing W →+* R) (s t : R)
    (hs : f (clearedSecantCoordinates W 1) * s = 1)
    (ht : f (clearedTangentCoordinates W 1) * t = 1) (i : Fin 3) :
    f (clearedSecantCoordinates W i) * s =
      f (clearedTangentCoordinates W i) * t :=
  clearedCross_normalize _ _ _ _ s t
    (clearedSecantTangent_cross_map W f i 1) hs ht

/-- On the mixed secant-Y/tangent-denominator open, the secant denominator
and tangent Y entry have explicit inverses. -/
theorem clearedSecantY_tangentZ_inverses {R : Type*} [CommRing R]
    (f : SecantPairRing W →+* R) (s t : R)
    (hs : f (clearedSecantCoordinates W 1) * s = 1)
    (ht : f (tangentDenominator W) * t = 1) :
    f (secantDifference W) *
        (f (secantDifference W) ^ 2 * f (clearedTangentCoordinates W 1) * s * t ^ 3) = 1 ∧
      f (clearedTangentCoordinates W 1) * (f (secantDifference W) ^ 3 * s * t ^ 3) = 1 := by
  have h := clearedSecantTangent_cross_map W f 1 2
  rw [clearedSecantCoordinates_two, clearedTangentCoordinates_two, map_pow, map_pow] at h
  exact clearedCross_mixed_inverses _ _ _ _ s t h hs ht

/-- The symmetric mixed tangent-Y/secant-denominator consequence. -/
theorem clearedTangentY_secantZ_inverses {R : Type*} [CommRing R]
    (f : SecantPairRing W →+* R) (s t : R)
    (hs : f (clearedTangentCoordinates W 1) * s = 1)
    (ht : f (secantDifference W) * t = 1) :
    f (tangentDenominator W) *
        (f (tangentDenominator W) ^ 2 * f (clearedSecantCoordinates W 1) * s * t ^ 3) = 1 ∧
      f (clearedSecantCoordinates W 1) * (f (tangentDenominator W) ^ 3 * s * t ^ 3) = 1 := by
  have h := (clearedSecantTangent_cross_map W f 1 2).symm
  rw [clearedSecantCoordinates_two, clearedTangentCoordinates_two, map_pow, map_pow] at h
  have h' : f (clearedTangentCoordinates W 1) * f (secantDifference W) ^ 3 =
      f (tangentDenominator W) ^ 3 * f (clearedSecantCoordinates W 1) := by
    simpa only [mul_comm] using! h
  exact clearedCross_mixed_inverses _ _ _ _ s t h' hs ht

end VasiuICM.WeierstrassCubic
