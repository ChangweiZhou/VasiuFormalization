import RequestProject.Vasiu.WeierstrassCubicSecantCoefficientMap
import RequestProject.Vasiu.CommutativeTensorSquareMap

/-! # Affine algebra maps on the actual secant localization

The actual affine algebra map is kept abstract while the tensor and
localization construction is checked. Its specified unit scaling of X
derives invertibility on the original secant open.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (f : AffineCoordinateRing W →ₐ[A] AffineCoordinateRing V)

local instance secantAffineCore_pairSelfDistrib (U : WeierstrassCurve A) :
    DistribMulAction (SecantPairRing U) (SecantPairRing U) :=
  (Semiring.toModule : Module (SecantPairRing U) (SecantPairRing U)).toDistribMulAction

local instance secantAffineCore_affineSelfDistrib (U : WeierstrassCurve A) :
    DistribMulAction (AffineCoordinateRing U) (AffineCoordinateRing U) :=
  (Semiring.toModule : Module (AffineCoordinateRing U) (AffineCoordinateRing U)).toDistribMulAction

private def secantAffinePairMap : SecantPairRing W →+* SecantRing V :=
  tensorSquareComposite f (algebraMap (SecantPairRing V) (SecantRing V))


private theorem secantAffinePairMap_left (b : AffineCoordinateRing W) :
    secantAffinePairMap W V f (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
      secantLeft V (f b) :=
  tensorSquareComposite_left f (algebraMap (SecantPairRing V) (SecantRing V)) b


private theorem secantAffinePairMap_right (b : AffineCoordinateRing W) :
    secantAffinePairMap W V f (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
      secantRight V (f b) :=
  tensorSquareComposite_right f (algebraMap (SecantPairRing V) (SecantRing V)) b


private theorem secantAffinePairMap_difference (a b : A)
    (hx : f (affineX W) = algebraMap A (AffineCoordinateRing V) a * affineX V +
      algebraMap A (AffineCoordinateRing V) b) :
    secantAffinePairMap W V f (secantDifference W) =
      secantBaseMap V a *
        (secantLeft V (affineX V) -
          secantRight V (affineX V)) := by
  change secantAffinePairMap W V f
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W) -
      Algebra.TensorProduct.includeRight
        (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W)) = _
  rw [RingHom.map_sub (α := SecantPairRing W) (β := SecantRing V)
    (secantAffinePairMap W V f), secantAffinePairMap_left,
    secantAffinePairMap_right, hx]
  simp only [RingHom.map_add (α := AffineCoordinateRing V) (β := SecantRing V) (secantLeft V),
    RingHom.map_add (α := AffineCoordinateRing V) (β := SecantRing V) (secantRight V),
    RingHom.map_mul (α := AffineCoordinateRing V) (β := SecantRing V) (secantLeft V),
    RingHom.map_mul (α := AffineCoordinateRing V) (β := SecantRing V) (secantRight V),
    secantLeft_base, secantRight_base]
  ring


/-- The induced map on the genuine secant localization. -/
def secantAffineMap (a b : A) (ha : IsUnit a)
    (hx : f (affineX W) = algebraMap A (AffineCoordinateRing V) a * affineX V +
      algebraMap A (AffineCoordinateRing V) b) : SecantRing W →+* SecantRing V :=
  Localization.awayLift (secantAffinePairMap W V f) (secantDifference W) (by
    rw [secantAffinePairMap_difference W V f a b hx]
    exact (ha.map (secantBaseMap V)).mul
      (IsUnit.of_mul_eq_one_right (secantInverse V)
        (secantInverse_mul_difference V)))

variable (a b : A) (ha : IsUnit a)
variable (hx : f (affineX W) = algebraMap A (AffineCoordinateRing V) a * affineX V +
  algebraMap A (AffineCoordinateRing V) b)

private theorem secantAffineMap_map (c : SecantPairRing W) :
    secantAffineMap W V f a b ha hx (algebraMap (SecantPairRing W) (SecantRing W) c) =
      secantAffinePairMap W V f c := by
  unfold secantAffineMap
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem secantAffineMap_left (c : AffineCoordinateRing W) :
    secantAffineMap W V f a b ha hx (secantLeft W c) =
      secantLeft V (f c) := by
  change secantAffineMap W V f a b ha hx (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) c)) = _
  rw [secantAffineMap_map, secantAffinePairMap_left]

@[simp] theorem secantAffineMap_right (c : AffineCoordinateRing W) :
    secantAffineMap W V f a b ha hx (secantRight W c) =
      secantRight V (f c) := by
  change secantAffineMap W V f a b ha hx (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) c)) = _
  rw [secantAffineMap_map, secantAffinePairMap_right]

@[simp] theorem secantAffineMap_base (c : A) :
    secantAffineMap W V f a b ha hx (secantBaseMap W c) = secantBaseMap V c := by
  rw [← secantLeft_base W c, secantAffineMap_left,
    AlgHom.commutes, secantLeft_base]

end VasiuICM.WeierstrassCubic


