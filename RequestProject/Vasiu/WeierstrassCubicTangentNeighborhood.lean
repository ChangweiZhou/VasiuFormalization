import RequestProject.Vasiu.WeierstrassCubicSecant

/-! # An actual tangent-neighborhood chart of relative Weierstrass addition

In the existing affine-pair ring put
`D = y₁ + y₂ + a₁*x₂ + a₃` and
`N = x₁² + x₁*x₂ + x₂² + a₂*(x₁+x₂) + a₄ - a₁*y₁`.
The two intrinsic cubic equations give `(y₂-y₁)*D = (x₂-x₁)*N`.
On the principal open where D is invertible, the slope N/D defines an actual
addition morphism into the existing projective cubic. The proof works over
arbitrary commutative rings and never cancels x₁-x₂.

The diagonal restriction of D is the Y partial derivative. This is an open
neighborhood in the relative square, not just a construction on its diagonal.
The last section proves agreement with the accepted secant morphism on the
common principal open where `(x₁-x₂)*D` is invertible.

No coverage, complementary vertical/infinity charts, gluing, or group law is
claimed here.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem tangent_divided_difference {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ y₁ y₂ : R)
    (h₁ : V.toAffine.Equation x₁ y₁) (h₂ : V.toAffine.Equation x₂ y₂) :
    (y₂ - y₁) * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
      (x₂ - x₁) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
        V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) := by
  have h₁' := (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp h₁
  have h₂' := (WeierstrassCurve.Affine.equation_iff' x₂ y₂).mp h₂
  linear_combination h₂' - h₁'

private theorem tangent_cubic_third_root {R : Type*} [CommRing R]
    (b c k x₁ x₂ : R)
    (h₁ : -x₁ ^ 3 + b * x₁ ^ 2 + c * x₁ + k = 0)
    (hc₀ : -x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c = 0) :
    -(b - x₁ - x₂) ^ 3 + b * (b - x₁ - x₂) ^ 2 +
      c * (b - x₁ - x₂) + k = 0 := by
  have hc : c = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - b * (x₁ + x₂) := by
    linear_combination hc₀
  have hk : k = x₁ * x₂ * (b - x₁ - x₂) := by
    linear_combination h₁ - x₁ * hc₀
  rw [hc, hk]
  ring

private theorem tangent_equation_of_inverse {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ y₁ y₂ u : R)
    (h₁ : V.toAffine.Equation x₁ y₁) (h₂ : V.toAffine.Equation x₂ y₂)
    (hu : u * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) = 1) :
    V.toAffine.Equation
      (V.toAffine.addX x₁ x₂
        ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) * u))
      (V.toAffine.addY x₁ x₂ y₁
        ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) * u)) := by
  let ℓ : R :=
    (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) * u
  let b : R := ℓ ^ 2 + V.a₁ * ℓ - V.a₂
  let c : R := -(2 * x₁ * ℓ ^ 2 +
    (V.a₁ * x₁ - 2 * y₁ - V.a₃) * ℓ + (-V.a₁ * y₁ + V.a₄))
  let k : R := -(-x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + V.a₃ * x₁) * ℓ -
    (y₁ ^ 2 + V.a₃ * y₁ - V.a₆))
  have hd := tangent_divided_difference V x₁ x₂ y₁ y₂ h₁ h₂
  have hline : ℓ * (x₂ - x₁) + y₁ = y₂ := by
    dsimp [ℓ]
    linear_combination -u * hd + (y₂ - y₁) * hu
  have hN : ℓ * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁ := by
    dsimp [ℓ]
    linear_combination
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) * hu
  have hc₀ : -x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c = 0 := by
    dsimp only [b, c]
    linear_combination hN + ℓ * hline
  have heval (t : R) : (V.toAffine.addPolynomial x₁ y₁ ℓ).eval t =
      (ℓ * (t - x₁) + y₁) ^ 2 + V.a₁ * t * (ℓ * (t - x₁) + y₁) +
        V.a₃ * (ℓ * (t - x₁) + y₁) -
          (t ^ 3 + V.a₂ * t ^ 2 + V.a₄ * t + V.a₆) := by
    simp only [WeierstrassCurve.Affine.addPolynomial,
      WeierstrassCurve.Affine.linePolynomial, WeierstrassCurve.Affine.polynomial,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hnormal (t : R) : (V.toAffine.addPolynomial x₁ y₁ ℓ).eval t =
      -t ^ 3 + b * t ^ 2 + c * t + k := by
    rw [WeierstrassCurve.Affine.addPolynomial_eq]
    simp only [Cubic.toPoly, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    dsimp [b, c, k]
    ring
  have hp₁ : -x₁ ^ 3 + b * x₁ ^ 2 + c * x₁ + k = 0 := by
    rw [← hnormal, heval]
    simpa only [sub_self, mul_zero, zero_add] using!
      (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp h₁
  change V.toAffine.Equation (V.toAffine.addX x₁ x₂ ℓ)
    (V.toAffine.negY (V.toAffine.addX x₁ x₂ ℓ) (V.toAffine.negAddY x₁ x₂ y₁ ℓ))
  apply (WeierstrassCurve.Affine.equation_neg _ _).mpr
  rw [WeierstrassCurve.Affine.equation_add_iff, hnormal]
  change -(b - x₁ - x₂) ^ 3 + b * (b - x₁ - x₂) ^ 2 +
    c * (b - x₁ - x₂) + k = 0
  exact tangent_cubic_third_root b c k x₁ x₂ hp₁ hc₀

private theorem tangent_affine_equation_of_ringHom {R : Type*} [CommRing R]
    (f : AffineCoordinateRing W →+* R) :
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

/-- First factor of the accepted, canonically instantiated affine-pair ring. -/
def tangentPairLeft : AffineCoordinateRing W →+* SecantPairRing W :=
  Algebra.TensorProduct.includeLeftRingHom
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)

/-- Second factor of the accepted, canonically instantiated affine-pair ring. -/
def tangentPairRight : AffineCoordinateRing W →+* SecantPairRing W :=
  (Algebra.TensorProduct.includeRight
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)).toRingHom

@[simp] theorem tangentPairLeft_base (a : A) :
    tangentPairLeft W (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (SecantPairRing W) a := rfl

@[simp] theorem tangentPairRight_base (a : A) :
    tangentPairRight W (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (SecantPairRing W) a := by
  exact (Algebra.TensorProduct.includeRight
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)).commutes a

/-- The function cutting out the tangent neighborhood in the actual affine square. -/
def tangentDenominator : SecantPairRing W :=
  tangentPairLeft W (affineY W) + tangentPairRight W (affineY W) +
    algebraMap A (SecantPairRing W) W.a₁ * tangentPairRight W (affineX W) +
      algebraMap A (SecantPairRing W) W.a₃

/-- The intrinsic divided-difference numerator in the actual affine-pair ring. -/
def tangentNumerator : SecantPairRing W :=
  tangentPairLeft W (affineX W) ^ 2 +
    tangentPairLeft W (affineX W) * tangentPairRight W (affineX W) +
      tangentPairRight W (affineX W) ^ 2 +
        algebraMap A (SecantPairRing W) W.a₂ *
          (tangentPairLeft W (affineX W) + tangentPairRight W (affineX W)) +
            algebraMap A (SecantPairRing W) W.a₄ -
              algebraMap A (SecantPairRing W) W.a₁ * tangentPairLeft W (affineY W)

/-- The divided-difference identity follows from the two universal cubic equations. -/
theorem tangentPair_divided_difference :
    (tangentPairRight W (affineY W) - tangentPairLeft W (affineY W)) *
        tangentDenominator W =
      (tangentPairRight W (affineX W) - tangentPairLeft W (affineX W)) *
        tangentNumerator W := by
  have hl : (tangentPairLeft W).comp (algebraMap A (AffineCoordinateRing W)) =
      algebraMap A (SecantPairRing W) := RingHom.ext (tangentPairLeft_base W)
  have hr : (tangentPairRight W).comp (algebraMap A (AffineCoordinateRing W)) =
      algebraMap A (SecantPairRing W) := RingHom.ext (tangentPairRight_base W)
  have h₁ := tangent_affine_equation_of_ringHom W (tangentPairLeft W)
  have h₂ := tangent_affine_equation_of_ringHom W (tangentPairRight W)
  rw [hl] at h₁
  rw [hr] at h₂
  exact tangent_divided_difference (W.map (algebraMap A (SecantPairRing W)))
    (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
    (tangentPairLeft W (affineY W)) (tangentPairRight W (affineY W)) h₁ h₂

/-- Pullback of functions along the actual affine diagonal. -/
def tangentPairDiagonal : SecantPairRing W →+* AffineCoordinateRing W :=
  (Algebra.TensorProduct.lmul' (S := AffineCoordinateRing W) A).toRingHom

@[simp] theorem tangentPairDiagonal_left (a : AffineCoordinateRing W) :
    tangentPairDiagonal W (tangentPairLeft W a) = a := by
  change a * 1 = a
  exact mul_one a

@[simp] theorem tangentPairDiagonal_right (a : AffineCoordinateRing W) :
    tangentPairDiagonal W (tangentPairRight W a) = a := by
  change 1 * a = a
  exact one_mul a

@[simp] theorem tangentPairDiagonal_base (a : A) :
    tangentPairDiagonal W (algebraMap A (SecantPairRing W) a) =
      algebraMap A (AffineCoordinateRing W) a := by
  exact (Algebra.TensorProduct.lmul' (S := AffineCoordinateRing W) A).commutes a

/-- On the diagonal the denominator is the actual Y partial derivative. -/
theorem tangentDenominator_diagonal :
    tangentPairDiagonal W (tangentDenominator W) =
      (W.map (algebraMap A (AffineCoordinateRing W))).toAffine.polynomialY.evalEval
        (affineX W) (affineY W) := by
  rw [WeierstrassCurve.Affine.evalEval_polynomialY]
  simp only [tangentDenominator,
    RingHom.map_add (α := SecantPairRing W) (β := AffineCoordinateRing W)
      (tangentPairDiagonal W),
    RingHom.map_mul (α := SecantPairRing W) (β := AffineCoordinateRing W)
      (tangentPairDiagonal W), tangentPairDiagonal_left,
    tangentPairDiagonal_right, tangentPairDiagonal_base]
  change affineY W + affineY W +
      algebraMap A (AffineCoordinateRing W) W.a₁ * affineX W +
        algebraMap A (AffineCoordinateRing W) W.a₃ = _
  dsimp only [WeierstrassCurve.toAffine, WeierstrassCurve.map]
  ring

/-- Coordinate ring of the actual principal open where the denominator is invertible. -/
abbrev TangentNeighborhoodRing := Localization.Away (tangentDenominator W)

def tangentNeighborhoodBaseMap : A →+* TangentNeighborhoodRing W :=
  (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)).comp
    (algebraMap A (SecantPairRing W))

def tangentNeighborhoodLeft : AffineCoordinateRing W →+* TangentNeighborhoodRing W :=
  (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)).comp (tangentPairLeft W)

def tangentNeighborhoodRight : AffineCoordinateRing W →+* TangentNeighborhoodRing W :=
  (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)).comp (tangentPairRight W)

@[simp] theorem tangentNeighborhoodLeft_base (a : A) :
    tangentNeighborhoodLeft W (algebraMap A (AffineCoordinateRing W) a) =
      tangentNeighborhoodBaseMap W a := rfl

@[simp] theorem tangentNeighborhoodRight_base (a : A) :
    tangentNeighborhoodRight W (algebraMap A (AffineCoordinateRing W) a) =
      tangentNeighborhoodBaseMap W a := by
  change algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)
      (tangentPairRight W (algebraMap A (AffineCoordinateRing W) a)) = _
  rw [tangentPairRight_base]
  rfl

def tangentNeighborhoodInverse : TangentNeighborhoodRing W :=
  IsLocalization.Away.invSelf (S := TangentNeighborhoodRing W) (tangentDenominator W)

theorem tangentNeighborhoodInverse_mul_denominator :
    tangentNeighborhoodInverse W *
      (tangentNeighborhoodLeft W (affineY W) + tangentNeighborhoodRight W (affineY W) +
        tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodRight W (affineX W) +
          tangentNeighborhoodBaseMap W W.a₃) = 1 := by
  have h := IsLocalization.Away.mul_invSelf
    (S := TangentNeighborhoodRing W) (tangentDenominator W)
  change algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentDenominator W) *
    tangentNeighborhoodInverse W = 1 at h
  rw [mul_comm] at h
  simpa only [tangentDenominator,
    RingHom.map_add (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    RingHom.map_mul (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)), tangentNeighborhoodLeft,
    tangentNeighborhoodRight, tangentNeighborhoodBaseMap, RingHom.comp_apply] using h

/-- The slope N/D, without inverting the X-coordinate difference. -/
def tangentNeighborhoodSlope : TangentNeighborhoodRing W :=
  algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentNumerator W) *
    tangentNeighborhoodInverse W

theorem tangentNeighborhoodSlope_formula :
    tangentNeighborhoodSlope W =
      (tangentNeighborhoodLeft W (affineX W) ^ 2 +
        tangentNeighborhoodLeft W (affineX W) * tangentNeighborhoodRight W (affineX W) +
          tangentNeighborhoodRight W (affineX W) ^ 2 +
            tangentNeighborhoodBaseMap W W.a₂ *
              (tangentNeighborhoodLeft W (affineX W) + tangentNeighborhoodRight W (affineX W)) +
                tangentNeighborhoodBaseMap W W.a₄ -
                  tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodLeft W (affineY W)) *
                    tangentNeighborhoodInverse W := by
  simp only [tangentNeighborhoodSlope, tangentNumerator,
    RingHom.map_sub (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    RingHom.map_add (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    RingHom.map_mul (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    RingHom.map_pow (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    tangentNeighborhoodLeft, tangentNeighborhoodRight, tangentNeighborhoodBaseMap,
    RingHom.comp_apply]

/-- The line relation holds on this entire open neighborhood, including its diagonal. -/
theorem tangentNeighborhoodSlope_mul_difference :
    tangentNeighborhoodSlope W *
      (tangentNeighborhoodLeft W (affineX W) - tangentNeighborhoodRight W (affineX W)) =
        tangentNeighborhoodLeft W (affineY W) - tangentNeighborhoodRight W (affineY W) := by
  have hd := congrArg (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))
    (tangentPair_divided_difference W)
  simp only [
    RingHom.map_mul (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)),
    RingHom.map_sub (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)), tangentDenominator,
    RingHom.map_add (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)), tangentNeighborhoodLeft,
    tangentNeighborhoodRight, tangentNeighborhoodBaseMap, RingHom.comp_apply] at hd
  have hu := tangentNeighborhoodInverse_mul_denominator W
  dsimp only [tangentNeighborhoodLeft, tangentNeighborhoodRight,
    tangentNeighborhoodBaseMap, RingHom.comp_apply] at hu
  dsimp only [tangentNeighborhoodSlope, tangentNeighborhoodLeft,
    tangentNeighborhoodRight, RingHom.comp_apply]
  linear_combination tangentNeighborhoodInverse W * hd -
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairRight W (affineY W)) -
      algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairLeft W (affineY W))) * hu

def tangentNeighborhoodSumX : TangentNeighborhoodRing W :=
  (W.map (tangentNeighborhoodBaseMap W)).toAffine.addX
    (tangentNeighborhoodLeft W (affineX W)) (tangentNeighborhoodRight W (affineX W))
    (tangentNeighborhoodSlope W)

def tangentNeighborhoodSumY : TangentNeighborhoodRing W :=
  (W.map (tangentNeighborhoodBaseMap W)).toAffine.addY
    (tangentNeighborhoodLeft W (affineX W)) (tangentNeighborhoodRight W (affineX W))
    (tangentNeighborhoodLeft W (affineY W)) (tangentNeighborhoodSlope W)

/-- The actual N/D formulas satisfy the cubic over every commutative coefficient ring. -/
theorem tangentNeighborhoodSum_equation :
    (W.map (tangentNeighborhoodBaseMap W)).toAffine.Equation
      (tangentNeighborhoodSumX W) (tangentNeighborhoodSumY W) := by
  have hl : (tangentNeighborhoodLeft W).comp (algebraMap A (AffineCoordinateRing W)) =
      tangentNeighborhoodBaseMap W := RingHom.ext (tangentNeighborhoodLeft_base W)
  have hr : (tangentNeighborhoodRight W).comp (algebraMap A (AffineCoordinateRing W)) =
      tangentNeighborhoodBaseMap W := RingHom.ext (tangentNeighborhoodRight_base W)
  have h₁ := tangent_affine_equation_of_ringHom W (tangentNeighborhoodLeft W)
  have h₂ := tangent_affine_equation_of_ringHom W (tangentNeighborhoodRight W)
  rw [hl] at h₁
  rw [hr] at h₂
  dsimp only [tangentNeighborhoodSumX, tangentNeighborhoodSumY]
  rw [tangentNeighborhoodSlope_formula]
  exact tangent_equation_of_inverse (W.map (tangentNeighborhoodBaseMap W))
    (tangentNeighborhoodLeft W (affineX W)) (tangentNeighborhoodRight W (affineX W))
    (tangentNeighborhoodLeft W (affineY W)) (tangentNeighborhoodRight W (affineY W))
    (tangentNeighborhoodInverse W) h₁ h₂ (tangentNeighborhoodInverse_mul_denominator W)

private theorem tangentNeighborhoodSum_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (tangentNeighborhoodBaseMap W) (tangentNeighborhoodSumX W))
      (tangentNeighborhoodSumY W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply,
    ← WeierstrassCurve.Affine.map_polynomial]
  exact tangentNeighborhoodSum_equation W

/-- The formula descends through the intrinsic cubic relation. -/
def tangentNeighborhoodSumRingHom : AffineCoordinateRing W →+* TangentNeighborhoodRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (tangentNeighborhoodBaseMap W) (tangentNeighborhoodSumX W))
    (tangentNeighborhoodSumY W) (tangentNeighborhoodSum_relation W)

@[simp] theorem tangentNeighborhoodSumRingHom_X :
    tangentNeighborhoodSumRingHom W (affineX W) = tangentNeighborhoodSumX W := by
  change AdjoinRoot.lift _ _ (tangentNeighborhoodSum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = tangentNeighborhoodSumX W
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem tangentNeighborhoodSumRingHom_Y :
    tangentNeighborhoodSumRingHom W (affineY W) = tangentNeighborhoodSumY W := by
  change AdjoinRoot.lift _ _ (tangentNeighborhoodSum_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = tangentNeighborhoodSumY W
  exact AdjoinRoot.lift_root _

@[simp] theorem tangentNeighborhoodSumRingHom_base (a : A) :
    tangentNeighborhoodSumRingHom W (algebraMap A (AffineCoordinateRing W) a) =
      tangentNeighborhoodBaseMap W a := by
  change AdjoinRoot.lift _ _ (tangentNeighborhoodSum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = tangentNeighborhoodBaseMap W a
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def tangentAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance tangentAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (tangentAffinePairInclusion W) := by
  dsimp only [tangentAffinePairInclusion]
  infer_instance

def tangentNeighborhoodScheme : Scheme := Spec (CommRingCat.of (TangentNeighborhoodRing W))

/-- This is an actual open immersion into the original cubic's relative square. -/
def tangentNeighborhoodOpenInclusion :
    tangentNeighborhoodScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))) ≫
    (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
      tangentAffinePairInclusion W

instance tangentNeighborhoodOpenInclusion_isOpenImmersion :
    IsOpenImmersion (tangentNeighborhoodOpenInclusion W) := by
  dsimp only [tangentNeighborhoodOpenInclusion]
  infer_instance

@[reassoc] theorem tangentNeighborhoodOpenInclusion_fst :
    tangentNeighborhoodOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentNeighborhoodLeft W)) ≫ affineChartInclusion W := by
  simp only [tangentNeighborhoodOpenInclusion, tangentAffinePairInclusion, pullback.map,
    Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem tangentNeighborhoodOpenInclusion_snd :
    tangentNeighborhoodOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentNeighborhoodRight W)) ≫ affineChartInclusion W := by
  simp only [tangentNeighborhoodOpenInclusion, tangentAffinePairInclusion, pullback.map,
    Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem tangentNeighborhoodOpenInclusion_over :
    tangentNeighborhoodOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W = Spec.map (CommRingCat.ofHom (tangentNeighborhoodBaseMap W)) := by
  rw [← Category.assoc, tangentNeighborhoodOpenInclusion_fst, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp]
  rfl

/-- The tangent-neighborhood sum into the existing projective scheme. -/
def tangentNeighborhoodSum : tangentNeighborhoodScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (tangentNeighborhoodSumRingHom W)) ≫ affineChartInclusion W

theorem tangentNeighborhoodSum_through_chart :
    tangentNeighborhoodSum W = Spec.map (CommRingCat.ofHom (tangentNeighborhoodSumRingHom W)) ≫
      Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫ zChartInclusion W := rfl

@[reassoc] theorem tangentNeighborhoodSum_over :
    tangentNeighborhoodSum W ≫ structureMorphism W =
      tangentNeighborhoodOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W := by
  rw [tangentNeighborhoodOpenInclusion_over]
  simp only [tangentNeighborhoodSum, Category.assoc, affineChartInclusion_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact tangentNeighborhoodSumRingHom_base W

/-! The genuine common principal open and equality of the two actual sums. -/

abbrev TangentSecantOverlapRing :=
  Localization.Away (secantDifference W * tangentDenominator W)

/-- Restriction from the secant chart to the common principal open. -/
def tangentSecantOverlapFromSecant : SecantRing W →+* TangentSecantOverlapRing W :=
  IsLocalization.Away.awayToAwayRight (S := SecantRing W) (P := TangentSecantOverlapRing W)
    (secantDifference W) (tangentDenominator W)

/-- Restriction from the tangent neighborhood to the common principal open. -/
def tangentSecantOverlapFromTangent :
    TangentNeighborhoodRing W →+* TangentSecantOverlapRing W :=
  IsLocalization.Away.awayToAwayLeft
    (S := TangentNeighborhoodRing W) (P := TangentSecantOverlapRing W)
    (tangentDenominator W) (secantDifference W)

@[simp] theorem tangentSecantOverlapFromSecant_pair (a : SecantPairRing W) :
    tangentSecantOverlapFromSecant W (algebraMap (SecantPairRing W) (SecantRing W) a) =
      algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) a :=
  IsLocalization.Away.awayToAwayRight_eq (secantDifference W) (tangentDenominator W) a

@[simp] theorem tangentSecantOverlapFromTangent_pair (a : SecantPairRing W) :
    tangentSecantOverlapFromTangent W
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) a) =
      algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) a :=
  IsLocalization.Away.awayToAwayLeft_eq (tangentDenominator W) (secantDifference W) a

def tangentSecantOverlapBaseMap : A →+* TangentSecantOverlapRing W :=
  (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W)).comp
    (algebraMap A (SecantPairRing W))

def tangentSecantOverlapLeft : AffineCoordinateRing W →+* TangentSecantOverlapRing W :=
  (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W)).comp (tangentPairLeft W)

def tangentSecantOverlapRight : AffineCoordinateRing W →+* TangentSecantOverlapRing W :=
  (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W)).comp (tangentPairRight W)

@[simp] theorem tangentSecantOverlapFromSecant_base (a : A) :
    tangentSecantOverlapFromSecant W (secantBaseMap W a) =
      tangentSecantOverlapBaseMap W a :=
  tangentSecantOverlapFromSecant_pair W (algebraMap A (SecantPairRing W) a)

@[simp] theorem tangentSecantOverlapFromTangent_base (a : A) :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodBaseMap W a) =
      tangentSecantOverlapBaseMap W a :=
  tangentSecantOverlapFromTangent_pair W (algebraMap A (SecantPairRing W) a)

@[simp] theorem tangentSecantOverlapFromSecant_left (a : AffineCoordinateRing W) :
    tangentSecantOverlapFromSecant W (secantLeft W a) = tangentSecantOverlapLeft W a :=
  tangentSecantOverlapFromSecant_pair W (tangentPairLeft W a)

@[simp] theorem tangentSecantOverlapFromTangent_left (a : AffineCoordinateRing W) :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodLeft W a) =
      tangentSecantOverlapLeft W a :=
  tangentSecantOverlapFromTangent_pair W (tangentPairLeft W a)

@[simp] theorem tangentSecantOverlapFromSecant_right (a : AffineCoordinateRing W) :
    tangentSecantOverlapFromSecant W (secantRight W a) = tangentSecantOverlapRight W a :=
  tangentSecantOverlapFromSecant_pair W (tangentPairRight W a)

@[simp] theorem tangentSecantOverlapFromTangent_right (a : AffineCoordinateRing W) :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodRight W a) =
      tangentSecantOverlapRight W a :=
  tangentSecantOverlapFromTangent_pair W (tangentPairRight W a)

/-- The N/D slope equals the accepted secant slope wherever both are defined. -/
theorem tangentSecantOverlap_slope :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodSlope W) =
      tangentSecantOverlapFromSecant W (secantSlope W) := by
  have hline := congrArg (tangentSecantOverlapFromTangent W)
    (tangentNeighborhoodSlope_mul_difference W)
  simp only [map_mul, RingHom.map_sub, tangentSecantOverlapFromTangent_left,
    tangentSecantOverlapFromTangent_right] at hline
  have hinv := congrArg (tangentSecantOverlapFromSecant W) (secantInverse_mul_difference W)
  simp only [map_mul, RingHom.map_sub, map_one, tangentSecantOverlapFromSecant_left,
    tangentSecantOverlapFromSecant_right] at hinv
  change tangentSecantOverlapFromTangent W (tangentNeighborhoodSlope W) =
    tangentSecantOverlapFromSecant W
      ((secantLeft W (affineY W) - secantRight W (affineY W)) * secantInverse W)
  rw [map_mul, RingHom.map_sub, tangentSecantOverlapFromSecant_left,
    tangentSecantOverlapFromSecant_right]
  linear_combination
    tangentSecantOverlapFromSecant W (secantInverse W) * hline -
      tangentSecantOverlapFromTangent W (tangentNeighborhoodSlope W) * hinv

theorem tangentSecantOverlap_sumX :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodSumX W) =
      tangentSecantOverlapFromSecant W (secantSumX W) := by
  change tangentSecantOverlapFromTangent W
      (tangentNeighborhoodSlope W ^ 2 +
        tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodSlope W -
          tangentNeighborhoodBaseMap W W.a₂ - tangentNeighborhoodLeft W (affineX W) -
            tangentNeighborhoodRight W (affineX W)) =
    tangentSecantOverlapFromSecant W
      (secantSlope W ^ 2 + secantBaseMap W W.a₁ * secantSlope W -
        secantBaseMap W W.a₂ - secantLeft W (affineX W) - secantRight W (affineX W))
  simp only [
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_mul (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_sub (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_add (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_mul (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_pow (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W), tangentSecantOverlap_slope,
    tangentSecantOverlapFromTangent_base, tangentSecantOverlapFromSecant_base,
    tangentSecantOverlapFromTangent_left, tangentSecantOverlapFromSecant_left,
    tangentSecantOverlapFromTangent_right, tangentSecantOverlapFromSecant_right]

theorem tangentSecantOverlap_sumY :
    tangentSecantOverlapFromTangent W (tangentNeighborhoodSumY W) =
      tangentSecantOverlapFromSecant W (secantSumY W) := by
  change tangentSecantOverlapFromTangent W
      (-(tangentNeighborhoodSlope W *
        (tangentNeighborhoodSumX W - tangentNeighborhoodLeft W (affineX W)) +
          tangentNeighborhoodLeft W (affineY W)) -
            tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodSumX W -
              tangentNeighborhoodBaseMap W W.a₃) =
    tangentSecantOverlapFromSecant W
      (-(secantSlope W * (secantSumX W - secantLeft W (affineX W)) + secantLeft W (affineY W)) -
        secantBaseMap W W.a₁ * secantSumX W - secantBaseMap W W.a₃)
  simp only [
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_neg (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_mul (α := TangentNeighborhoodRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromTangent W),
    RingHom.map_sub (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_neg (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_add (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W),
    RingHom.map_mul (α := SecantRing W) (β := TangentSecantOverlapRing W)
      (tangentSecantOverlapFromSecant W), tangentSecantOverlap_slope,
    tangentSecantOverlap_sumX, tangentSecantOverlapFromTangent_base,
    tangentSecantOverlapFromSecant_base, tangentSecantOverlapFromTangent_left,
    tangentSecantOverlapFromSecant_left]

/-- Equality of the actual quotient-ring maps, checked on coefficients, X, and Y. -/
theorem tangentSecantOverlap_sumRingHom :
    (tangentSecantOverlapFromTangent W).comp (tangentNeighborhoodSumRingHom W) =
      (tangentSecantOverlapFromSecant W).comp (secantSumRingHom W) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change tangentSecantOverlapFromTangent W
          (tangentNeighborhoodSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
        tangentSecantOverlapFromSecant W
          (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a))
      rw [tangentNeighborhoodSumRingHom_base, secantSumRingHom_base,
        tangentSecantOverlapFromTangent_base, tangentSecantOverlapFromSecant_base]
    · change tangentSecantOverlapFromTangent W
          (tangentNeighborhoodSumRingHom W (affineX W)) =
        tangentSecantOverlapFromSecant W (secantSumRingHom W (affineX W))
      rw [tangentNeighborhoodSumRingHom_X, secantSumRingHom_X, tangentSecantOverlap_sumX]
  · change tangentSecantOverlapFromTangent W
        (tangentNeighborhoodSumRingHom W (affineY W)) =
      tangentSecantOverlapFromSecant W (secantSumRingHom W (affineY W))
    rw [tangentNeighborhoodSumRingHom_Y, secantSumRingHom_Y, tangentSecantOverlap_sumY]

def tangentSecantOverlapScheme : Scheme := Spec (CommRingCat.of (TangentSecantOverlapRing W))

def tangentSecantOverlapToSecant : tangentSecantOverlapScheme W ⟶ secantScheme W :=
  Spec.map (CommRingCat.ofHom (tangentSecantOverlapFromSecant W))

def tangentSecantOverlapToTangent :
    tangentSecantOverlapScheme W ⟶ tangentNeighborhoodScheme W :=
  Spec.map (CommRingCat.ofHom (tangentSecantOverlapFromTangent W))

/-- The principal open of the affine square where the product of denominators is invertible. -/
def tangentSecantOverlapOpenInclusion :
    tangentSecantOverlapScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentSecantOverlapRing W))) ≫
    (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
      tangentAffinePairInclusion W

instance tangentSecantOverlapOpenInclusion_isOpenImmersion :
    IsOpenImmersion (tangentSecantOverlapOpenInclusion W) := by
  dsimp only [tangentSecantOverlapOpenInclusion]
  infer_instance

@[reassoc] theorem tangentSecantOverlapToTangent_open :
    tangentSecantOverlapToTangent W ≫ tangentNeighborhoodOpenInclusion W =
      tangentSecantOverlapOpenInclusion W := by
  have h : (tangentSecantOverlapFromTangent W).comp
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)) =
        algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) :=
    RingHom.ext (tangentSecantOverlapFromTangent_pair W)
  simp only [tangentSecantOverlapToTangent, tangentNeighborhoodOpenInclusion,
    tangentSecantOverlapOpenInclusion]
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((tangentSecantOverlapFromTangent W).comp
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))) ≫ _ = _
  rw [h]

@[reassoc] theorem tangentSecantOverlapToSecant_open :
    tangentSecantOverlapToSecant W ≫ secantOpenInclusion W =
      tangentSecantOverlapOpenInclusion W := by
  have h : (tangentSecantOverlapFromSecant W).comp
      (algebraMap (SecantPairRing W) (SecantRing W)) =
        algebraMap (SecantPairRing W) (TangentSecantOverlapRing W) :=
    RingHom.ext (tangentSecantOverlapFromSecant_pair W)
  change Spec.map (CommRingCat.ofHom (tangentSecantOverlapFromSecant W)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))) ≫
        (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
          tangentAffinePairInclusion W) = tangentSecantOverlapOpenInclusion W
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((tangentSecantOverlapFromSecant W).comp
      (algebraMap (SecantPairRing W) (SecantRing W)))) ≫ _ = _
  rw [h]
  rfl

instance tangentSecantOverlapToTangent_isOpenImmersion :
    IsOpenImmersion (tangentSecantOverlapToTangent W) := by
  haveI : IsOpenImmersion
      (tangentSecantOverlapToTangent W ≫ tangentNeighborhoodOpenInclusion W) := by
    rw [tangentSecantOverlapToTangent_open]
    infer_instance
  exact IsOpenImmersion.of_comp (tangentSecantOverlapToTangent W)
    (tangentNeighborhoodOpenInclusion W)

instance tangentSecantOverlapToSecant_isOpenImmersion :
    IsOpenImmersion (tangentSecantOverlapToSecant W) := by
  haveI : IsOpenImmersion (tangentSecantOverlapToSecant W ≫ secantOpenInclusion W) := by
    rw [tangentSecantOverlapToSecant_open]
    infer_instance
  exact IsOpenImmersion.of_comp (tangentSecantOverlapToSecant W) (secantOpenInclusion W)

/-- Actual morphism agreement on the common principal open in the relative square. -/
@[reassoc] theorem tangentNeighborhoodSum_agrees_secantSum :
    tangentSecantOverlapToTangent W ≫ tangentNeighborhoodSum W =
      tangentSecantOverlapToSecant W ≫ secantSum W := by
  simp only [tangentSecantOverlapToTangent, tangentSecantOverlapToSecant,
    tangentNeighborhoodSum, secantSum, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((tangentSecantOverlapFromTangent W).comp (tangentNeighborhoodSumRingHom W))) ≫
        affineChartInclusion W =
    Spec.map (CommRingCat.ofHom
      ((tangentSecantOverlapFromSecant W).comp (secantSumRingHom W))) ≫ affineChartInclusion W
  rw [tangentSecantOverlap_sumRingHom]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.tangentPairLeft
#print axioms VasiuICM.WeierstrassCubic.tangentPairRight
#print axioms VasiuICM.WeierstrassCubic.tangentPairLeft_base
#print axioms VasiuICM.WeierstrassCubic.tangentPairRight_base
#print axioms VasiuICM.WeierstrassCubic.tangentDenominator
#print axioms VasiuICM.WeierstrassCubic.tangentNumerator
#print axioms VasiuICM.WeierstrassCubic.tangentPair_divided_difference
#print axioms VasiuICM.WeierstrassCubic.tangentPairDiagonal
#print axioms VasiuICM.WeierstrassCubic.tangentPairDiagonal_left
#print axioms VasiuICM.WeierstrassCubic.tangentPairDiagonal_right
#print axioms VasiuICM.WeierstrassCubic.tangentPairDiagonal_base
#print axioms VasiuICM.WeierstrassCubic.tangentDenominator_diagonal
#print axioms VasiuICM.WeierstrassCubic.TangentNeighborhoodRing
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodBaseMap
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodLeft
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodRight
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodLeft_base
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodRight_base
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodInverse
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodInverse_mul_denominator
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope_formula
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope_mul_difference
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumX
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumY
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_equation
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_X
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_Y
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_base
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodScheme
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_fst
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_snd
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_over
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_through_chart
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_over
#print axioms VasiuICM.WeierstrassCubic.TangentSecantOverlapRing
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_pair
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_pair
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapBaseMap
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapLeft
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapRight
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_base
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_base
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_left
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_left
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_right
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_right
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_slope
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumX
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumY
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumRingHom
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapScheme
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapOpenInclusion
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapOpenInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_open
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_open
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_agrees_secantSum
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_fst_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_snd_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_over_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_over_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_open_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_open_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_agrees_secantSum_assoc
