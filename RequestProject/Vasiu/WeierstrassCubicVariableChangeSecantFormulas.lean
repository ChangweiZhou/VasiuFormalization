import RequestProject.Vasiu.WeierstrassCubicVariableChangeSecantMap
import RequestProject.Vasiu.WeierstrassCubicVariableChangeSecantCoefficients

/-! # Exact secant naturality under admissible variable changes

The actual secant localization map carries inverse differences, slopes and
sum coordinates to the specified transformed expressions over every ring.
The final equality is between the actual affine output ring maps.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

universe u
variable {A : Type u} [CommRing A]

private theorem inverse_of_scaled {B : Type*} [CommRing B] (d i j U I : B)
    (hj : j * (U * d) = 1) (hi : i * d = 1) (hU : U * I = 1) : j = I * i := by
  apply (IsUnit.of_mul_eq_one_right i hi).mul_right_cancel
  linear_combination I * hj - (j * d) * hU - I * hi

private theorem slope_of_scaled {B : Type*} [CommRing B]
    (U₃ S₂ I U S x₁ x₂ y₁ y₂ T d : B)
    (hU : U₃ * I = U) (hS : S₂ * I = S) (hd : d * (x₁ - x₂) = 1) :
    ((U₃ * y₁ + S₂ * x₁ + T) - (U₃ * y₂ + S₂ * x₂ + T)) * (I * d) =
      U * ((y₁ - y₂) * d) + S := by
  linear_combination (y₁ - y₂) * d * hU + (x₁ - x₂) * d * hS + S * hd

local instance variableChangeFormulas_pairSelfDistrib (U : WeierstrassCurve A) :
    DistribMulAction (SecantPairRing U) (SecantPairRing U) :=
  (Semiring.toModule : Module (SecantPairRing U) (SecantPairRing U)).toDistribMulAction

local instance variableChangeFormulas_affineSelfDistrib (U : WeierstrassCurve A) :
    DistribMulAction (AffineCoordinateRing U) (AffineCoordinateRing U) :=
  (Semiring.toModule : Module (AffineCoordinateRing U) (AffineCoordinateRing U)).toDistribMulAction

variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

private theorem secantVariableChangeMap_difference :
    secantVariableChangeMap W v
      (secantLeft W (affineX W) - secantRight W (affineX W)) =
      secantBaseMap (v • W) ((v.u : A) ^ 2) *
        (secantLeft (v • W) (affineX (v • W)) -
          secantRight (v • W) (affineX (v • W))) := by
  rw [RingHom.map_sub (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v), secantVariableChangeMap_left, secantVariableChangeMap_right,
    affineVariableChangeRingHom_X]
  simp only [RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)),
    secantLeft_base, secantRight_base]
  ring

@[simp] theorem secantVariableChangeMap_inverse :
    secantVariableChangeMap W v (secantInverse W) =
      secantBaseMap (v • W) ((↑v.u⁻¹ : A) ^ 2) * secantInverse (v • W) := by
  have h := congrArg (secantVariableChangeMap W v) (secantInverse_mul_difference W)
  rw [RingHom.map_mul (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v), secantVariableChangeMap_difference,
    RingHom.map_one (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v)] at h
  apply inverse_of_scaled _ _ _ _ _ h (secantInverse_mul_difference (v • W))
  rw [← RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)), ← mul_pow, Units.mul_inv, one_pow, RingHom.map_one (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W))]

@[simp] theorem secantVariableChangeMap_slope :
    secantVariableChangeMap W v (secantSlope W) =
      secantBaseMap (v • W) (v.u : A) * secantSlope (v • W) +
        secantBaseMap (v • W) v.s := by
  have hU : secantBaseMap (v • W) ((v.u : A) ^ 3) *
      secantBaseMap (v • W) ((↑v.u⁻¹ : A) ^ 2) = secantBaseMap (v • W) (v.u : A) := by
    rw [← RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W))]
    congr 1
    calc
      (v.u : A) ^ 3 * (↑v.u⁻¹ : A) ^ 2 =
          (v.u : A) * ((v.u : A) ^ 2 * (↑v.u⁻¹ : A) ^ 2) := by ring
      _ = (v.u : A) := by rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hS : secantBaseMap (v • W) (v.s * (v.u : A) ^ 2) *
      secantBaseMap (v • W) ((↑v.u⁻¹ : A) ^ 2) = secantBaseMap (v • W) v.s := by
    rw [← RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)), mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  simp only [secantSlope, RingHom.map_mul (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_sub (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)), secantVariableChangeMap_left,
    secantVariableChangeMap_right, affineVariableChangeRingHom_Y,
    secantVariableChangeMap_inverse, secantLeft_base, secantRight_base]
  exact slope_of_scaled _ _ _ _ _ _ _ _ _ _ _ hU hS
    (secantInverse_mul_difference (v • W))

private theorem secantVariableChange_scaled_a₁ :
    secantBaseMap (v • W) (v.u : A) * secantBaseMap (v • W) (v • W).a₁ =
      secantBaseMap (v • W) W.a₁ + 2 * secantBaseMap (v • W) v.s := by
  simpa only [RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    RingHom.map_add (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    map_ofNat (secantBaseMap (v • W))] using
    congrArg (secantBaseMap (v • W)) (variableChange_scaled_a₁ W v)

private theorem secantVariableChange_scaled_a₂ :
    secantBaseMap (v • W) (v.u : A) ^ 2 * secantBaseMap (v • W) (v • W).a₂ =
      secantBaseMap (v • W) W.a₂ - secantBaseMap (v • W) v.s *
        secantBaseMap (v • W) W.a₁ + 3 * secantBaseMap (v • W) v.r -
        secantBaseMap (v • W) v.s ^ 2 := by
  simpa only [RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    RingHom.map_add (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    RingHom.map_sub (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    map_pow (secantBaseMap (v • W)), map_ofNat (secantBaseMap (v • W))] using
    congrArg (secantBaseMap (v • W)) (variableChange_scaled_a₂ W v)

private theorem secantVariableChange_scaled_a₃ :
    secantBaseMap (v • W) (v.u : A) ^ 3 * secantBaseMap (v • W) (v • W).a₃ =
      secantBaseMap (v • W) W.a₃ + secantBaseMap (v • W) v.r *
        secantBaseMap (v • W) W.a₁ + 2 * secantBaseMap (v • W) v.t := by
  simpa only [RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    RingHom.map_add (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    map_pow (secantBaseMap (v • W)), map_ofNat (secantBaseMap (v • W))] using
    congrArg (secantBaseMap (v • W)) (variableChange_scaled_a₃ W v)

@[simp] theorem secantVariableChangeMap_sumX :
    secantVariableChangeMap W v (secantSumX W) =
      secantBaseMap (v • W) ((v.u : A) ^ 2) * secantSumX (v • W) +
        secantBaseMap (v • W) v.r := by
  change secantVariableChangeMap W v
    (secantSlope W ^ 2 + secantBaseMap W W.a₁ * secantSlope W -
      secantBaseMap W W.a₂ - secantLeft W (affineX W) - secantRight W (affineX W)) =
    secantBaseMap (v • W) ((v.u : A) ^ 2) *
      (secantSlope (v • W) ^ 2 + secantBaseMap (v • W) (v • W).a₁ * secantSlope (v • W) -
        secantBaseMap (v • W) (v • W).a₂ - secantLeft (v • W) (affineX (v • W)) -
        secantRight (v • W) (affineX (v • W))) + secantBaseMap (v • W) v.r
  simp only [RingHom.map_sub (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_add (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_mul (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    map_pow (secantVariableChangeMap W v), RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantRight (v • W)),
    map_pow (secantBaseMap (v • W)), secantVariableChangeMap_slope,
    secantVariableChangeMap_base, secantVariableChangeMap_left,
    secantVariableChangeMap_right, affineVariableChangeRingHom_X,
    secantLeft_base, secantRight_base]
  exact VariableChangeSecantAlgebra.sumX_compatible _ _ _ _ _ _ _ _ _ _
    (secantVariableChange_scaled_a₁ W v) (secantVariableChange_scaled_a₂ W v)

@[simp] theorem secantVariableChangeMap_sumY :
    secantVariableChangeMap W v (secantSumY W) =
      secantBaseMap (v • W) ((v.u : A) ^ 3) * secantSumY (v • W) +
        secantBaseMap (v • W) (v.s * (v.u : A) ^ 2) * secantSumX (v • W) +
        secantBaseMap (v • W) v.t := by
  change secantVariableChangeMap W v
    (-(secantSlope W * (secantSumX W - secantLeft W (affineX W)) +
        secantLeft W (affineY W)) - secantBaseMap W W.a₁ * secantSumX W -
      secantBaseMap W W.a₃) =
    secantBaseMap (v • W) ((v.u : A) ^ 3) *
      (-(secantSlope (v • W) * (secantSumX (v • W) -
          secantLeft (v • W) (affineX (v • W))) + secantLeft (v • W) (affineY (v • W))) -
        secantBaseMap (v • W) (v • W).a₁ * secantSumX (v • W) -
        secantBaseMap (v • W) (v • W).a₃) +
      secantBaseMap (v • W) (v.s * (v.u : A) ^ 2) * secantSumX (v • W) +
      secantBaseMap (v • W) v.t
  simp only [RingHom.map_sub (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_neg (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_add (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_mul (α := SecantRing W) (β := SecantRing (v • W)) (secantVariableChangeMap W v),
    RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantLeft (v • W)), RingHom.map_mul (α := A) (β := SecantRing (v • W)) (secantBaseMap (v • W)),
    map_pow (secantBaseMap (v • W)), secantVariableChangeMap_slope,
    secantVariableChangeMap_sumX, secantVariableChangeMap_base,
    secantVariableChangeMap_left, affineVariableChangeRingHom_X,
    affineVariableChangeRingHom_Y, secantLeft_base]
  exact VariableChangeSecantAlgebra.sumY_compatible _ _ _ _ _ _ _ _ _ _ _ _
    (secantVariableChange_scaled_a₁ W v) (secantVariableChange_scaled_a₃ W v)

/-- Exact naturality of the original affine secant output ring maps. -/
theorem secantSumRingHom_variableChange :
    (secantVariableChangeMap W v).comp (secantSumRingHom W) =
      (secantSumRingHom (v • W)).comp (affineVariableChangeRingHom W v) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change secantVariableChangeMap W v
        (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
          secantSumRingHom (v • W)
            (affineVariableChangeRingHom W v (algebraMap A (AffineCoordinateRing W) a))
      rw [secantSumRingHom_base, secantVariableChangeMap_base,
        affineVariableChangeRingHom_base, secantSumRingHom_base]
    · change secantVariableChangeMap W v (secantSumRingHom W (affineX W)) =
        secantSumRingHom (v • W) (affineVariableChangeRingHom W v (affineX W))
      simp only [secantSumRingHom_X, secantVariableChangeMap_sumX,
        affineVariableChangeRingHom_X, RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantSumRingHom (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantSumRingHom (v • W)),
        secantSumRingHom_base]
  · change secantVariableChangeMap W v (secantSumRingHom W (affineY W)) =
      secantSumRingHom (v • W) (affineVariableChangeRingHom W v (affineY W))
    simp only [secantSumRingHom_Y, secantVariableChangeMap_sumY,
      affineVariableChangeRingHom_X, affineVariableChangeRingHom_Y,
      RingHom.map_add (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantSumRingHom (v • W)),
    RingHom.map_mul (α := AffineCoordinateRing (v • W)) (β := SecantRing (v • W)) (secantSumRingHom (v • W)),
      secantSumRingHom_base, secantSumRingHom_X]

end VasiuICM.WeierstrassCubic
