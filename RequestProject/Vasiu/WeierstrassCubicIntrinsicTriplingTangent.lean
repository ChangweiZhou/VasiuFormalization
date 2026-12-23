import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingRegularity
import RequestProject.Vasiu.WeierstrassCubicTangentNeighborhood

/-! # The actual doubled input on the tripling comparison open -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring

local notation "W₃" => (WeierstrassCurve.mk a1 0 a3 0 0)
local notation "j₃" => triplingComparisonMap a1 a3
local notation "L₃" => TriplingComparisonRing a1 a3

local instance : DistribMulAction (AffineCoordinateRing W₃) (AffineCoordinateRing W₃) :=
  (Semiring.toModule : Module (AffineCoordinateRing W₃) (AffineCoordinateRing W₃)).toDistribMulAction

def triplingComparisonInverse : L₃ :=
  IsLocalization.Away.invSelf (S := L₃)
    (triplingComparisonD a1 a3 * triplingComparisonPsi a1 a3)
def triplingDInverse : L₃ := j₃ (triplingComparisonPsi a1 a3) * triplingComparisonInverse a1 a3
def triplingPsiInverse : L₃ := j₃ (triplingComparisonD a1 a3) * triplingComparisonInverse a1 a3

theorem triplingD_mul_inverse : j₃ (triplingComparisonD a1 a3) * triplingDInverse a1 a3 = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := L₃)
    (triplingComparisonD a1 a3 * triplingComparisonPsi a1 a3)
  change j₃ (triplingComparisonD a1 a3 * triplingComparisonPsi a1 a3) *
    triplingComparisonInverse a1 a3 = 1 at h
  simpa only [map_mul, triplingDInverse, mul_assoc] using! h

theorem triplingPsi_mul_inverse : j₃ (triplingComparisonPsi a1 a3) * triplingPsiInverse a1 a3 = 1 := by
  calc
    _ = j₃ (triplingComparisonD a1 a3) * triplingDInverse a1 a3 := by
      unfold triplingDInverse triplingPsiInverse
      ring
    _ = 1 := triplingD_mul_inverse a1 a3

theorem triplingComparisonD_isUnit : IsUnit (j₃ (triplingComparisonD a1 a3)) :=
  ⟨⟨_, triplingDInverse a1 a3, triplingD_mul_inverse a1 a3,
    by rw [mul_comm]; exact triplingD_mul_inverse a1 a3⟩, rfl⟩
theorem triplingComparisonPsi_isUnit : IsUnit (j₃ (triplingComparisonPsi a1 a3)) :=
  ⟨⟨_, triplingPsiInverse a1 a3, triplingPsi_mul_inverse a1 a3,
    by rw [mul_comm]; exact triplingPsi_mul_inverse a1 a3⟩, rfl⟩

def triplingComparisonBase : A →+* L₃ := (j₃).comp (algebraMap A (AffineCoordinateRing W₃))

@[simp] theorem triplingComparisonMap_base (a : A) :
    j₃ (algebraMap A (AffineCoordinateRing W₃) a) = algebraMap A L₃ a :=
  (IsScalarTower.algebraMap_apply A (AffineCoordinateRing W₃) L₃ a).symm

theorem triplingComparisonMap_D :
    j₃ (triplingComparisonD a1 a3) =
      IntrinsicTriplingAlgebra.denominator (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) (j₃ (affineY W₃)) := by
  simp only [triplingComparisonD, IntrinsicTriplingAlgebra.denominator,
    RingHom.map_add (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_mul (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    (map_ofNat (R := AffineCoordinateRing W₃) (S := L₃) (triplingComparisonMap a1 a3)), triplingComparisonBase, RingHom.comp_apply]

theorem triplingComparisonMap_Psi :
    j₃ (triplingComparisonPsi a1 a3) =
      TripleFormula.psi3 (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) := by
  simp only [triplingComparisonPsi, TripleFormula.psi3,
    RingHom.map_add (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_mul (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_pow (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    (map_ofNat (R := AffineCoordinateRing W₃) (S := L₃) (triplingComparisonMap a1 a3)), triplingComparisonBase, RingHom.comp_apply]

theorem triplingComparison_mappedEquation :
    j₃ (affineY W₃) ^ 2 + triplingComparisonBase a1 a3 a1 *
      j₃ (affineX W₃) * j₃ (affineY W₃) +
        triplingComparisonBase a1 a3 a3 * j₃ (affineY W₃) = j₃ (affineX W₃) ^ 3 := by
  simpa only [RingHom.map_add (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_mul (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_pow (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3), triplingComparisonBase, RingHom.comp_apply]
    using congrArg j₃ (triplingComparison_equation a1 a3)

theorem triplingTangentPair_denominator :
    ((j₃).comp (tangentPairDiagonal W₃)) (tangentDenominator W₃) =
      j₃ (triplingComparisonD a1 a3) := by
  simp only [RingHom.comp_apply, tangentDenominator,
    RingHom.map_add (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_add (α := SecantPairRing W₃) (β := AffineCoordinateRing W₃) (tangentPairDiagonal W₃),
    RingHom.map_mul (α := AffineCoordinateRing W₃) (β := L₃) (triplingComparisonMap a1 a3),
    RingHom.map_mul (α := SecantPairRing W₃) (β := AffineCoordinateRing W₃) (tangentPairDiagonal W₃),
    tangentPairDiagonal_left, tangentPairDiagonal_right, tangentPairDiagonal_base,
    triplingComparisonD, IntrinsicTriplingAlgebra.denominator,
    (map_ofNat (R := AffineCoordinateRing W₃) (S := L₃) (triplingComparisonMap a1 a3))]
  ring

def triplingTangentPullback : TangentNeighborhoodRing W₃ →+* L₃ :=
  Localization.awayLift ((j₃).comp (tangentPairDiagonal W₃)) (tangentDenominator W₃)
    (by rw [triplingTangentPair_denominator]; exact triplingComparisonD_isUnit a1 a3)

@[simp] theorem triplingTangentPullback_map (b : SecantPairRing W₃) :
    triplingTangentPullback a1 a3 (algebraMap (SecantPairRing W₃) (TangentNeighborhoodRing W₃) b) =
      j₃ (tangentPairDiagonal W₃ b) := by
  unfold triplingTangentPullback
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem triplingTangentPullback_left (b : AffineCoordinateRing W₃) :
    triplingTangentPullback a1 a3 (tangentNeighborhoodLeft W₃ b) = j₃ b := by
  change triplingTangentPullback a1 a3 (algebraMap _ _ (tangentPairLeft W₃ b)) = _
  rw [triplingTangentPullback_map, tangentPairDiagonal_left]

@[simp] theorem triplingTangentPullback_right (b : AffineCoordinateRing W₃) :
    triplingTangentPullback a1 a3 (tangentNeighborhoodRight W₃ b) = j₃ b := by
  change triplingTangentPullback a1 a3 (algebraMap _ _ (tangentPairRight W₃ b)) = _
  rw [triplingTangentPullback_map, tangentPairDiagonal_right]

@[simp] theorem triplingTangentPullback_base (a : A) :
    triplingTangentPullback a1 a3 (tangentNeighborhoodBaseMap W₃ a) =
      triplingComparisonBase a1 a3 a := by
  change triplingTangentPullback a1 a3 (tangentNeighborhoodBaseMap W₃ a) =
    j₃ (algebraMap A (AffineCoordinateRing W₃) a)
  rw [← tangentNeighborhoodLeft_base, triplingTangentPullback_left]

theorem triplingTangentPullback_inverse :
    triplingTangentPullback a1 a3 (tangentNeighborhoodInverse W₃) = triplingDInverse a1 a3 := by
  apply (triplingComparisonD_isUnit a1 a3).mul_right_cancel
  have h := congrArg (triplingTangentPullback a1 a3)
    (tangentNeighborhoodInverse_mul_denominator W₃)
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_add (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_one (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3), triplingTangentPullback_left,
    triplingTangentPullback_right, triplingTangentPullback_base] at h
  calc
    triplingTangentPullback a1 a3 (tangentNeighborhoodInverse W₃) *
        j₃ (triplingComparisonD a1 a3) = 1 := by
      rw [triplingComparisonMap_D]
      convert h using 1 <;> simp only [IntrinsicTriplingAlgebra.denominator] <;> ring
    _ = triplingDInverse a1 a3 * j₃ (triplingComparisonD a1 a3) := by
      -- Mathlib v4.31: rewriting under the localization's `One` is no longer type correct.
      first
        | (rw [mul_comm, triplingD_mul_inverse])
        | exact ((mul_comm _ _).trans (triplingD_mul_inverse ..)).symm
        | exact (triplingD_mul_inverse ..).symm

theorem triplingTangentPullback_slope :
    triplingTangentPullback a1 a3 (tangentNeighborhoodSlope W₃) =
      IntrinsicTriplingAlgebra.tangentNumerator (triplingComparisonBase a1 a3 a1)
        (j₃ (affineX W₃)) (j₃ (affineY W₃)) * triplingDInverse a1 a3 := by
  rw [tangentNeighborhoodSlope_formula]
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_add (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_sub (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_pow (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_zero (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_zero (α := A) (β := L₃) (triplingComparisonBase a1 a3),
    RingHom.map_zero (α := A) (β := TangentNeighborhoodRing W₃) (tangentNeighborhoodBaseMap W₃),
    triplingTangentPullback_left, triplingTangentPullback_right,
    triplingTangentPullback_base, triplingTangentPullback_inverse,
    IntrinsicTriplingAlgebra.tangentNumerator]
  ring

def triplingDoublePullback : AffineCoordinateRing W₃ →+* L₃ :=
  (triplingTangentPullback a1 a3).comp (tangentNeighborhoodSumRingHom W₃)

@[simp] theorem triplingDoublePullback_base (a : A) :
    triplingDoublePullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a) =
      triplingComparisonBase a1 a3 a := by
  simp only [triplingDoublePullback, RingHom.comp_apply,
    tangentNeighborhoodSumRingHom_base, triplingTangentPullback_base]

theorem triplingDoublePullback_X :
    triplingDoublePullback a1 a3 (affineX W₃) =
      IntrinsicTriplingAlgebra.doubleXNumerator
        (triplingComparisonBase a1 a3 a1) (triplingComparisonBase a1 a3 a3)
        (j₃ (affineX W₃)) (j₃ (affineY W₃)) * triplingDInverse a1 a3 ^ 2 := by
  have hd := triplingD_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  rw [IntrinsicTriplingAlgebra.doubleX_formula _ _ _ _ _ hd]
  simp only [triplingDoublePullback, RingHom.comp_apply, tangentNeighborhoodSumRingHom_X,
    tangentNeighborhoodSumX, WeierstrassCurve.Affine.addX, WeierstrassCurve.map,
    RingHom.map_sub (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_add (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_pow (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_mul (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_zero (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_zero (α := A) (β := L₃) (triplingComparisonBase a1 a3),
    RingHom.map_zero (α := A) (β := TangentNeighborhoodRing W₃) (tangentNeighborhoodBaseMap W₃),
    triplingTangentPullback_left, triplingTangentPullback_right,
    triplingTangentPullback_base, triplingTangentPullback_slope]
  ring

theorem triplingDoublePullback_Y :
    triplingDoublePullback a1 a3 (affineY W₃) =
      IntrinsicTriplingAlgebra.doubleYNumerator
        (triplingComparisonBase a1 a3 a1) (triplingComparisonBase a1 a3 a3)
        (j₃ (affineX W₃)) (j₃ (affineY W₃)) * triplingDInverse a1 a3 ^ 3 := by
  have hd := triplingD_mul_inverse a1 a3
  rw [triplingComparisonMap_D] at hd
  rw [IntrinsicTriplingAlgebra.doubleY_formula _ _ _ _ _
    (triplingComparison_mappedEquation a1 a3) hd]
  rw [← triplingDoublePullback_X]
  change triplingTangentPullback a1 a3 (tangentNeighborhoodSumRingHom W₃ (affineY W₃)) = _
  rw [tangentNeighborhoodSumRingHom_Y]
  have hx : triplingTangentPullback a1 a3
      (((W₃).map (tangentNeighborhoodBaseMap W₃)).toAffine.addX
        (tangentNeighborhoodLeft W₃ (affineX W₃))
        (tangentNeighborhoodRight W₃ (affineX W₃)) (tangentNeighborhoodSlope W₃)) =
      triplingDoublePullback a1 a3 (affineX W₃) := by
    change triplingTangentPullback a1 a3 (tangentNeighborhoodSumX W₃) = _
    rw [triplingDoublePullback, RingHom.comp_apply, tangentNeighborhoodSumRingHom_X]
  have hc1 : triplingTangentPullback a1 a3
      (((W₃).map (tangentNeighborhoodBaseMap W₃)).toAffine.a₁) =
      triplingComparisonBase a1 a3 a1 := triplingTangentPullback_base a1 a3 a1
  have hc3 : triplingTangentPullback a1 a3
      (((W₃).map (tangentNeighborhoodBaseMap W₃)).toAffine.a₃) =
      triplingComparisonBase a1 a3 a3 := triplingTangentPullback_base a1 a3 a3
  simp only [tangentNeighborhoodSumY, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    RingHom.map_sub (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_add (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_mul (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    RingHom.map_neg (α := TangentNeighborhoodRing W₃) (β := L₃) (triplingTangentPullback a1 a3),
    triplingTangentPullback_left, triplingTangentPullback_right,
    triplingTangentPullback_base, triplingTangentPullback_slope, hc1, hc3, hx]

end VasiuICM.WeierstrassCubic
