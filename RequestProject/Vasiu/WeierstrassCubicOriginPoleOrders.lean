import RequestProject.Vasiu.WeierstrassCubicOriginIdeal
import RequestProject.Vasiu.WeierstrassCubicOriginPoleCoordinates

/-! # Strict pole bounds for the original affine coordinates

On the actual neighbourhood D(d), the origin parameter U is regular. Thus
restriction to D(U) is injective, and a proposed extension of f*U^n can be
tested against the actual origin augmentation after clearing one more U.
Since the original coordinates satisfy x*U^2 = d and y*U^3 = d, with d equal
to 1 at the origin, their bounds 2 and 3 are strict over every nontrivial
commutative coefficient ring. The coefficient-sensitive statements retain
nonzero zero divisors and nilpotents in the base ring.

These are statements about the original affine-coordinate ring and its
constructed map to the punctured neighbourhood. No full pole filtration or
coordinate-change classification is asserted.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Restriction to the punctured neighbourhood is injective because U is regular. -/
theorem puncturedOriginMap_injective : Function.Injective (puncturedOriginMap W) := by
  exact IsLocalization.injective (M := Submonoid.powers (originParameterU W))
    (PuncturedOriginRing W)
    (Submonoid.powers_le.mpr (originParameterU_isRegular W).mem_nonZeroDivisors)

@[simp] theorem originParameterAugmentation_D :
    originParameterAugmentation W (originParameterD W) = 1 := by
  exact (originParameterAugmentation_map W (originParameterDenominator W)).trans
    (yAugmentation_originParameterDenominator W)

@[simp] theorem originParameterAugmentation_base (a : A) :
    originParameterAugmentation W
      (originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = a := by
  exact (originParameterAugmentation_map W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)).trans
    (yAugmentation_base W a)

/-- The image of the original affine function becomes regular after multiplication
by U^n on the actual punctured origin neighbourhood. -/
def HasOriginPoleAtMost (f : AffineCoordinateRing W) (n : ℕ) : Prop :=
  ∃ g : OriginParameterRing W,
    puncturedOriginMap W g = puncturedOriginAffine W f * puncturedOriginU W ^ n

/-- Inject a clearing equality back into the unpunctured ring, then evaluate at
the actual origin. A numerator obtained using one additional U must vanish there. -/
theorem hasOriginPoleAtMost_augmentation_eq_zero
    {f : AffineCoordinateRing W} {n : ℕ} (hf : HasOriginPoleAtMost W f n)
    {g : OriginParameterRing W}
    (hg : puncturedOriginAffine W f * puncturedOriginU W ^ (n + 1) =
      puncturedOriginMap W g) :
    originParameterAugmentation W g = 0 := by
  obtain ⟨h, hh⟩ := hf
  have hmul : h * originParameterU W = g := by
    apply puncturedOriginMap_injective W
    calc
      puncturedOriginMap W (h * originParameterU W) =
          puncturedOriginMap W h * puncturedOriginU W := map_mul _ _ _
      _ = (puncturedOriginAffine W f * puncturedOriginU W ^ n) *
          puncturedOriginU W := by rw [hh]
      _ = puncturedOriginAffine W f * puncturedOriginU W ^ (n + 1) := by
        rw [pow_succ, mul_assoc]
      _ = puncturedOriginMap W g := hg
  have haug := congrArg (originParameterAugmentation W) hmul
  simpa only [map_mul, originParameterAugmentation_U, mul_zero] using! haug.symm

theorem affineX_hasOriginPoleAtMost_two : HasOriginPoleAtMost W (affineX W) 2 :=
  ⟨originParameterD W, (puncturedOriginAffine_X_mul_U_sq W).symm⟩

theorem affineY_hasOriginPoleAtMost_three : HasOriginPoleAtMost W (affineY W) 3 :=
  ⟨originParameterD W, (puncturedOriginAffine_Y_mul_U_cube W).symm⟩

/-- A coefficient multiplying a function with numerator d cannot lower its pole
bound unless that coefficient is zero, even when the base has zero divisors. -/
theorem coeff_mul_hasOriginPoleAtMost_iff
    {f : AffineCoordinateRing W} {n : ℕ}
    (hf : puncturedOriginAffine W f * puncturedOriginU W ^ (n + 1) =
      puncturedOriginD W) (a : A) :
    HasOriginPoleAtMost W (algebraMap A (AffineCoordinateRing W) a * f) n ↔ a = 0 := by
  constructor
  · intro h
    have hclear :
        puncturedOriginAffine W (algebraMap A (AffineCoordinateRing W) a * f) *
            puncturedOriginU W ^ (n + 1) =
          puncturedOriginMap W
            (originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) *
              originParameterD W) := by
      rw [map_mul, puncturedOriginAffine_base, mul_assoc, hf, map_mul]
      rfl
    have haug := hasOriginPoleAtMost_augmentation_eq_zero W h hclear
    simpa only [map_mul, originParameterAugmentation_base,
      originParameterAugmentation_D, mul_one] using haug
  · intro ha
    subst a
    refine ⟨0, ?_⟩
    have hzero : algebraMap A (AffineCoordinateRing W) 0 * f = 0 := by
      rw [map_zero]
      exact zero_mul f
    rw [hzero, map_zero, map_zero]
    exact (zero_mul (puncturedOriginU W ^ n)).symm

/-- No nonzero base coefficient can lower the original x coordinate's bound to 1. -/
theorem coeff_mul_affineX_hasOriginPoleAtMost_one_iff (a : A) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) a * affineX W) 1 ↔ a = 0 :=
  coeff_mul_hasOriginPoleAtMost_iff W (puncturedOriginAffine_X_mul_U_sq W) a

/-- No nonzero base coefficient can lower the original y coordinate's bound to 2. -/
theorem coeff_mul_affineY_hasOriginPoleAtMost_two_iff (a : A) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) a * affineY W) 2 ↔ a = 0 :=
  coeff_mul_hasOriginPoleAtMost_iff W (puncturedOriginAffine_Y_mul_U_cube W) a

theorem affineX_not_hasOriginPoleAtMost_one [Nontrivial A] :
    ¬ HasOriginPoleAtMost W (affineX W) 1 := by
  intro h
  have haug := hasOriginPoleAtMost_augmentation_eq_zero W h
    (puncturedOriginAffine_X_mul_U_sq W)
  rw [originParameterAugmentation_D] at haug
  exact one_ne_zero haug

theorem affineY_not_hasOriginPoleAtMost_two [Nontrivial A] :
    ¬ HasOriginPoleAtMost W (affineY W) 2 := by
  intro h
  have haug := hasOriginPoleAtMost_augmentation_eq_zero W h
    (puncturedOriginAffine_Y_mul_U_cube W)
  rw [originParameterAugmentation_D] at haug
  exact one_ne_zero haug

/-- The original affine x and y have the strict bounds 2 and 3 at the actual origin. -/
theorem original_affine_coordinates_strict_pole_bounds [Nontrivial A] :
    (HasOriginPoleAtMost W (affineX W) 2 ∧
      ¬ HasOriginPoleAtMost W (affineX W) 1) ∧
    (HasOriginPoleAtMost W (affineY W) 3 ∧
      ¬ HasOriginPoleAtMost W (affineY W) 2) :=
  ⟨⟨affineX_hasOriginPoleAtMost_two W, affineX_not_hasOriginPoleAtMost_one W⟩,
    ⟨affineY_hasOriginPoleAtMost_three W, affineY_not_hasOriginPoleAtMost_two W⟩⟩

end VasiuICM.WeierstrassCubic
