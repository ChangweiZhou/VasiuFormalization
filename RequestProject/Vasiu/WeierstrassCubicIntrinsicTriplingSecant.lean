import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingTangent
import RequestProject.Vasiu.WeierstrassCubicSecantAssociativityMaps

/-! # The actual second secant in the tripling formula -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
local notation "W₃" => (WeierstrassCurve.mk a1 0 a3 0 0)
local notation "j₃" => triplingComparisonMap a1 a3
local notation "L₃" => TriplingComparisonRing a1 a3

local instance : DistribMulAction (AffineCoordinateRing W₃) (AffineCoordinateRing W₃) :=
  (Semiring.toModule : Module (AffineCoordinateRing W₃) (AffineCoordinateRing W₃)).toDistribMulAction

private def triplingDoubleAlg : AffineCoordinateRing W₃ →ₐ[A] L₃ where
  __ := triplingDoublePullback a1 a3
  commutes' a := by
    change triplingDoublePullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a) =
      algebraMap A L₃ a
    rw [triplingDoublePullback_base]
    exact triplingComparisonMap_base a1 a3 a

private def triplingInputAlg : AffineCoordinateRing W₃ →ₐ[A] L₃ where
  __ := j₃
  commutes' := triplingComparisonMap_base a1 a3

def triplingSecantPair : SecantPairRing W₃ →+* L₃ :=
  (Algebra.TensorProduct.lift (triplingDoubleAlg a1 a3) (triplingInputAlg a1 a3)
    (fun _ _ => Commute.all _ _)).toRingHom

@[simp] theorem triplingSecantPair_left (b : AffineCoordinateRing W₃) :
    triplingSecantPair a1 a3 (tangentPairLeft W₃ b) = triplingDoublePullback a1 a3 b := by
  change Algebra.TensorProduct.lift _ _ _ (b ⊗ₜ[A] (1 : AffineCoordinateRing W₃)) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] theorem triplingSecantPair_right (b : AffineCoordinateRing W₃) :
    triplingSecantPair a1 a3 (tangentPairRight W₃ b) = j₃ b := by
  change Algebra.TensorProduct.lift _ _ _ ((1 : AffineCoordinateRing W₃) ⊗ₜ[A] b) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem triplingSecantPair_difference :
    triplingSecantPair a1 a3 (secantDifference W₃) =
      triplingDoublePullback a1 a3 (affineX W₃) - j₃ (affineX W₃) := by
  change triplingSecantPair a1 a3 (tangentPairLeft W₃ (affineX W₃) -
    tangentPairRight W₃ (affineX W₃)) = _
  rw [RingHom.map_sub (α := SecantPairRing W₃) (β := L₃) (triplingSecantPair a1 a3),
    triplingSecantPair_left, triplingSecantPair_right]

theorem triplingSecantPair_inverse :
    (-j₃ (triplingComparisonD a1 a3) ^ 2 * triplingPsiInverse a1 a3) *
      triplingSecantPair a1 a3 (secantDifference W₃) = 1 := by
  have hd := triplingD_mul_inverse a1 a3
  have hp := triplingPsi_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  rw [triplingComparisonMap_Psi] at hp
  rw [triplingSecantPair_difference, triplingDoublePullback_X, triplingComparisonMap_D]
  exact IntrinsicTriplingAlgebra.secant_inverse _ _ _ _ _ _
    (triplingComparison_mappedEquation a1 a3) hd hp

theorem triplingSecantPair_difference_isUnit :
    IsUnit (triplingSecantPair a1 a3 (secantDifference W₃)) :=
  ⟨⟨_, -j₃ (triplingComparisonD a1 a3) ^ 2 * triplingPsiInverse a1 a3,
    by rw [mul_comm]; exact triplingSecantPair_inverse a1 a3,
    triplingSecantPair_inverse a1 a3⟩, rfl⟩

def triplingSecantPullback : SecantRing W₃ →+* L₃ :=
  Localization.awayLift (triplingSecantPair a1 a3) (secantDifference W₃)
    (triplingSecantPair_difference_isUnit a1 a3)

@[simp] theorem triplingSecantPullback_map (b : SecantPairRing W₃) :
    triplingSecantPullback a1 a3 (algebraMap (SecantPairRing W₃) (SecantRing W₃) b) =
      triplingSecantPair a1 a3 b := by
  unfold triplingSecantPullback
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem triplingSecantPullback_left (b : AffineCoordinateRing W₃) :
    triplingSecantPullback a1 a3 (secantLeft W₃ b) = triplingDoublePullback a1 a3 b := by
  change triplingSecantPullback a1 a3 (algebraMap _ _ (tangentPairLeft W₃ b)) = _
  rw [triplingSecantPullback_map, triplingSecantPair_left]

@[simp] theorem triplingSecantPullback_right (b : AffineCoordinateRing W₃) :
    triplingSecantPullback a1 a3 (secantRight W₃ b) = j₃ b := by
  change triplingSecantPullback a1 a3 (algebraMap _ _ (tangentPairRight W₃ b)) = _
  rw [triplingSecantPullback_map, triplingSecantPair_right]

@[simp] theorem triplingSecantPullback_base (a : A) :
    triplingSecantPullback a1 a3 (secantBaseMap W₃ a) = triplingComparisonBase a1 a3 a := by
  change triplingSecantPullback a1 a3 (secantBaseMap W₃ a) =
    j₃ (algebraMap A (AffineCoordinateRing W₃) a)
  rw [← secantRight_base, triplingSecantPullback_right]

theorem triplingSecantPullback_inverse :
    triplingSecantPullback a1 a3 (secantInverse W₃) =
      -j₃ (triplingComparisonD a1 a3) ^ 2 * triplingPsiInverse a1 a3 := by
  apply (triplingSecantPair_difference_isUnit a1 a3).mul_right_cancel
  have h := congrArg (triplingSecantPullback a1 a3) (secantInverse_mul_difference W₃)
  simp only [RingHom.map_mul (α := SecantRing W₃) (β := L₃) (triplingSecantPullback a1 a3),
    RingHom.map_sub (α := SecantRing W₃) (β := L₃) (triplingSecantPullback a1 a3),
    RingHom.map_one (α := SecantRing W₃) (β := L₃) (triplingSecantPullback a1 a3), triplingSecantPullback_left,
    triplingSecantPullback_right] at h
  rw [triplingSecantPair_inverse, triplingSecantPair_difference]
  exact h

theorem triplingSecantPullback_slope :
    triplingSecantPullback a1 a3 (secantSlope W₃) =
      IntrinsicTriplingAlgebra.secantNumerator
        (triplingComparisonBase a1 a3 a1) (triplingComparisonBase a1 a3 a3)
        (j₃ (affineX W₃)) (j₃ (affineY W₃)) *
          triplingDInverse a1 a3 * triplingPsiInverse a1 a3 := by
  have hd := triplingD_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  simp only [secantSlope,
    RingHom.map_mul (α := SecantRing W₃) (β := L₃) (triplingSecantPullback a1 a3),
    RingHom.map_sub (α := SecantRing W₃) (β := L₃) (triplingSecantPullback a1 a3), triplingSecantPullback_left,
    triplingSecantPullback_right, triplingSecantPullback_inverse,
    triplingDoublePullback_Y, triplingComparisonMap_D]
  exact IntrinsicTriplingAlgebra.secant_slope _ _ _ _ _ _ hd

def intrinsicTriplingAffinePullback : AffineCoordinateRing W₃ →+* L₃ :=
  (triplingSecantPullback a1 a3).comp (secantSumRingHom W₃)

@[simp] theorem intrinsicTriplingAffinePullback_base (a : A) :
    intrinsicTriplingAffinePullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a) =
      triplingComparisonBase a1 a3 a := by
  simp only [intrinsicTriplingAffinePullback, RingHom.comp_apply,
    secantSumRingHom_base, triplingSecantPullback_base]

theorem intrinsicTriplingAffinePullback_X :
    intrinsicTriplingAffinePullback a1 a3 (affineX W₃) =
      TripleFormula.npoly (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) * triplingPsiInverse a1 a3 ^ 2 := by
  have hd := triplingD_mul_inverse a1 a3
  have hp := triplingPsi_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  rw [triplingComparisonMap_Psi] at hp
  rw [← IntrinsicTriplingAlgebra.triplingX_formula _ _ _ _ _ _
    (triplingComparison_mappedEquation a1 a3) hd hp]
  change triplingSecantPullback a1 a3 (secantSumRingHom W₃ (affineX W₃)) = _
  rw [secantMap_sumX]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.map, RingHom.comp_apply,
    RingHom.map_zero (α := A) (β := L₃) (triplingComparisonBase a1 a3), triplingSecantPullback_left, triplingSecantPullback_right,
    triplingSecantPullback_base, triplingSecantPullback_slope,
    triplingDoublePullback_X]
  ring

theorem intrinsicTriplingAffinePullback_Y :
    intrinsicTriplingAffinePullback a1 a3 (affineY W₃) =
      TripleFormula.omegaPoly (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) (j₃ (affineY W₃)) *
          triplingPsiInverse a1 a3 ^ 3 := by
  have hd := triplingD_mul_inverse a1 a3
  have hp := triplingPsi_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  rw [triplingComparisonMap_Psi] at hp
  rw [← IntrinsicTriplingAlgebra.triplingY_formula _ _ _ _ _ _
    (triplingComparison_mappedEquation a1 a3) hd hp]
  rw [← intrinsicTriplingAffinePullback_X, ← triplingDoublePullback_X, ← triplingDoublePullback_Y]
  change triplingSecantPullback a1 a3 (secantSumRingHom W₃ (affineY W₃)) = _
  rw [secantMap_sumY]
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.map, RingHom.comp_apply,
    triplingSecantPullback_left, triplingSecantPullback_right,
    triplingSecantPullback_base, triplingSecantPullback_slope]
  have hx := secantMap_sumX W₃ (triplingSecantPullback a1 a3)
  simp only [WeierstrassCurve.map, RingHom.comp_apply,
    triplingSecantPullback_left, triplingSecantPullback_right,
    triplingSecantPullback_base, triplingSecantPullback_slope] at hx
  rw [← hx]
  rfl

end VasiuICM.WeierstrassCubic
