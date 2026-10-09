import RequestProject.Vasiu.WeierstrassCubicCoefficientOrigins

/-! # Coefficient naturality of the original secant formula

The map is built from the two original affine coefficient maps by the tensor
product and localization universal properties. The output comparison checks
the base and both actual affine coordinate generators.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private def secantCoefficientPair : SecantPairRing W →+* SecantRing (W.map f) :=
  letI : Algebra A (SecantRing (W.map f)) := ((secantBaseMap (W.map f)).comp f).toAlgebra
  let l : AffineCoordinateRing W →ₐ[A] SecantRing (W.map f) :=
    { __ := (secantLeft (W.map f)).comp (affineCoefficientMap W f)
      commutes' := fun a => by
        change secantLeft (W.map f)
          (affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a)) = _
        rw [affineCoefficientMap_base, secantLeft_base]
        rfl }
  let r : AffineCoordinateRing W →ₐ[A] SecantRing (W.map f) :=
    { __ := (secantRight (W.map f)).comp (affineCoefficientMap W f)
      commutes' := fun a => by
        change secantRight (W.map f)
          (affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a)) = _
        rw [affineCoefficientMap_base, secantRight_base]
        rfl }
  (Algebra.TensorProduct.lift l r (fun x y => Commute.all (l x) (r y))).toRingHom

private theorem secantCoefficientPair_left (b : AffineCoordinateRing W) :
    secantCoefficientPair W f (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
        secantLeft (W.map f) (affineCoefficientMap W f b) := by
  change secantCoefficientPair W f (b ⊗ₜ[A] (1 : AffineCoordinateRing W)) = _
  simp [secantCoefficientPair, Algebra.TensorProduct.lift_tmul]

private theorem secantCoefficientPair_right (b : AffineCoordinateRing W) :
    secantCoefficientPair W f (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
        secantRight (W.map f) (affineCoefficientMap W f b) := by
  change secantCoefficientPair W f ((1 : AffineCoordinateRing W) ⊗ₜ[A] b) = _
  simp [secantCoefficientPair, Algebra.TensorProduct.lift_tmul]

private theorem secantCoefficientPair_difference :
    secantCoefficientPair W f (secantDifference W) =
      algebraMap (SecantPairRing (W.map f)) (SecantRing (W.map f))
        (secantDifference (W.map f)) := by
  change secantCoefficientPair W f
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W) -
      Algebra.TensorProduct.includeRight
        (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W)) = _
  rw [RingHom.map_sub (α := SecantPairRing W) (β := SecantRing (W.map f))
    (secantCoefficientPair W f), secantCoefficientPair_left,
    secantCoefficientPair_right, affineCoefficientMap_X]
  change _ = algebraMap (SecantPairRing (W.map f)) (SecantRing (W.map f))
    (Algebra.TensorProduct.includeLeftRingHom
      (R := B) (A := AffineCoordinateRing (W.map f)) (B := AffineCoordinateRing (W.map f))
        (affineX (W.map f)) -
      Algebra.TensorProduct.includeRight
        (R := B) (A := AffineCoordinateRing (W.map f)) (B := AffineCoordinateRing (W.map f))
          (affineX (W.map f)))
  rw [RingHom.map_sub (α := SecantPairRing (W.map f)) (β := SecantRing (W.map f))
    (algebraMap (SecantPairRing (W.map f)) (SecantRing (W.map f)))]
  rfl

/-- The coefficient map on the actual secant localization. -/
def secantCoefficientMap : SecantRing W →+* SecantRing (W.map f) :=
  Localization.awayLift (secantCoefficientPair W f) (secantDifference W) (by
    rw [secantCoefficientPair_difference]
    exact IsLocalization.Away.algebraMap_isUnit (S := SecantRing (W.map f))
      (secantDifference (W.map f)))

private theorem secantCoefficientMap_map (b : SecantPairRing W) :
    secantCoefficientMap W f (algebraMap (SecantPairRing W) (SecantRing W) b) =
      secantCoefficientPair W f b := by
  unfold secantCoefficientMap
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem secantCoefficientMap_left (b : AffineCoordinateRing W) :
    secantCoefficientMap W f (secantLeft W b) =
      secantLeft (W.map f) (affineCoefficientMap W f b) := by
  change secantCoefficientMap W f (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b)) = _
  rw [secantCoefficientMap_map, secantCoefficientPair_left]

@[simp] theorem secantCoefficientMap_right (b : AffineCoordinateRing W) :
    secantCoefficientMap W f (secantRight W b) =
      secantRight (W.map f) (affineCoefficientMap W f b) := by
  change secantCoefficientMap W f (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b)) = _
  rw [secantCoefficientMap_map, secantCoefficientPair_right]

@[simp] theorem secantCoefficientMap_base (a : A) :
    secantCoefficientMap W f (secantBaseMap W a) = secantBaseMap (W.map f) (f a) := by
  rw [← secantLeft_base W a,
    secantCoefficientMap_left,
    affineCoefficientMap_base, secantLeft_base]

@[simp] theorem secantCoefficientMap_inverse :
    secantCoefficientMap W f (secantInverse W) = secantInverse (W.map f) := by
  have h := congrArg (secantCoefficientMap W f) (secantInverse_mul_difference W)
  simp only [RingHom.map_mul (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_sub (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_one (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    secantCoefficientMap_left,
    secantCoefficientMap_right, affineCoefficientMap_X] at h
  have hunit : IsUnit (secantLeft (W.map f) (affineX (W.map f)) -
      secantRight (W.map f) (affineX (W.map f))) := by
    exact IsUnit.of_mul_eq_one_right (secantInverse (W.map f))
      (secantInverse_mul_difference (W.map f))
  exact hunit.mul_right_cancel (h.trans (secantInverse_mul_difference (W.map f)).symm)

@[simp] theorem secantCoefficientMap_slope :
    secantCoefficientMap W f (secantSlope W) = secantSlope (W.map f) := by
  simp only [secantSlope,
    RingHom.map_mul (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_sub (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    secantCoefficientMap_left,
    secantCoefficientMap_right, affineCoefficientMap_Y, secantCoefficientMap_inverse]

@[simp] theorem secantCoefficientMap_sumX :
    secantCoefficientMap W f (secantSumX W) = secantSumX (W.map f) := by
  change secantCoefficientMap W f
    (secantSlope W ^ 2 + secantBaseMap W W.a₁ * secantSlope W -
      secantBaseMap W W.a₂ - secantLeft W (affineX W) - secantRight W (affineX W)) =
    secantSlope (W.map f) ^ 2 + secantBaseMap (W.map f) (f W.a₁) * secantSlope (W.map f) -
      secantBaseMap (W.map f) (f W.a₂) - secantLeft (W.map f) (affineX (W.map f)) -
        secantRight (W.map f) (affineX (W.map f))
  simp only [RingHom.map_sub (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_add (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_mul (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    map_pow (secantCoefficientMap W f),
    secantCoefficientMap_slope,
    secantCoefficientMap_base,
    secantCoefficientMap_left, secantCoefficientMap_right,
    affineCoefficientMap_X]

@[simp] theorem secantCoefficientMap_sumY :
    secantCoefficientMap W f (secantSumY W) = secantSumY (W.map f) := by
  change secantCoefficientMap W f
    (-(secantSlope W * (secantSumX W - secantLeft W (affineX W)) +
        secantLeft W (affineY W)) -
      secantBaseMap W W.a₁ * secantSumX W - secantBaseMap W W.a₃) = _
  change _ = -(secantSlope (W.map f) *
      (secantSumX (W.map f) - secantLeft (W.map f) (affineX (W.map f))) +
      secantLeft (W.map f) (affineY (W.map f))) -
    secantBaseMap (W.map f) (f W.a₁) * secantSumX (W.map f) -
      secantBaseMap (W.map f) (f W.a₃)
  simp only [RingHom.map_sub (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_neg (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_add (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    RingHom.map_mul (α := SecantRing W) (β := SecantRing (W.map f)) (secantCoefficientMap W f),
    secantCoefficientMap_slope,
    secantCoefficientMap_sumX, secantCoefficientMap_base,
    secantCoefficientMap_left,
    affineCoefficientMap_X, affineCoefficientMap_Y]

/-- Coefficient change commutes with the actual secant output ring map. -/
theorem secantSumRingHom_coefficient :
    (secantCoefficientMap W f).comp (secantSumRingHom W) =
      (secantSumRingHom (W.map f)).comp (affineCoefficientMap W f) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change secantCoefficientMap W f
        (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
          secantSumRingHom (W.map f)
            (affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a))
      simp only [secantSumRingHom_base, secantCoefficientMap_base,
        affineCoefficientMap_base]
    · change secantCoefficientMap W f (secantSumRingHom W (affineX W)) =
        secantSumRingHom (W.map f) (affineCoefficientMap W f (affineX W))
      simp only [secantSumRingHom_X, secantCoefficientMap_sumX, affineCoefficientMap_X]
  · change secantCoefficientMap W f (secantSumRingHom W (affineY W)) =
      secantSumRingHom (W.map f) (affineCoefficientMap W f (affineY W))
    simp only [secantSumRingHom_Y, secantCoefficientMap_sumY, affineCoefficientMap_Y]

@[reassoc] theorem secantSum_projectiveCoefficientMap :
    secantSum (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (secantCoefficientMap W f)) ≫ secantSum W := by
  simp only [secantSum, Category.assoc, affineChartInclusion_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact (secantSumRingHom_coefficient W f).symm

end VasiuICM.WeierstrassCubic
