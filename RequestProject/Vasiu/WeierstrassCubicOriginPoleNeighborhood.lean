import RequestProject.Vasiu.WeierstrassCubicOriginPoleOrders

/-! # Pole bounds after shrinking around the entire origin section

A denominator whose actual origin augmentation is a unit can be inverted
on a neighbourhood containing the whole origin section. The following
clearing condition permits precisely such an additional denominator. The
highest-numerator obstruction survives this shrinking, including over a
nonreduced coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- A regular numerator after clearing by a denominator invertible at the
actual origin section. Both ring maps are the constructed original maps. -/
def HasOriginPoleNear (f : AffineCoordinateRing W) (n : ℕ) : Prop :=
  ∃ s g : OriginParameterRing W,
    IsUnit (originParameterAugmentation W s) ∧
      puncturedOriginMap W g =
        puncturedOriginMap W s * (puncturedOriginAffine W f * puncturedOriginU W ^ n)

theorem hasOriginPoleAtMost_near {f : AffineCoordinateRing W} {n : ℕ}
    (hf : HasOriginPoleAtMost W f n) : HasOriginPoleNear W f n := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨1, g, ?_, ?_⟩
  · rw [map_one]
    exact isUnit_one
  · rw [map_one, one_mul]
    exact hg

/-- Shrinking by an element invertible on the origin cannot hide a nonzero
highest coefficient. No regularity of that extra denominator is assumed. -/
theorem hasOriginPoleNear_augmentation_eq_zero_of_lt
    {f : AffineCoordinateRing W} {n m : ℕ}
    (hf : HasOriginPoleNear W f n) (hnm : n < m)
    {a : OriginParameterRing W}
    (ha : puncturedOriginAffine W f * puncturedOriginU W ^ m =
      puncturedOriginMap W a) :
    originParameterAugmentation W a = 0 := by
  obtain ⟨s, g, hs, hg⟩ := hf
  have hmul : g * originParameterU W ^ (m - n) = s * a := by
    apply puncturedOriginMap_injective W
    calc
      puncturedOriginMap W (g * originParameterU W ^ (m - n)) =
          puncturedOriginMap W g * puncturedOriginU W ^ (m - n) := by
        rw [map_mul, map_pow]
        rfl
      _ = (puncturedOriginMap W s *
          (puncturedOriginAffine W f * puncturedOriginU W ^ n)) *
            puncturedOriginU W ^ (m - n) := by rw [hg]
      _ = puncturedOriginMap W s *
          (puncturedOriginAffine W f * puncturedOriginU W ^ m) := by
        rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hnm.le]
      _ = puncturedOriginMap W (s * a) := by rw [ha, map_mul]
  have hexp : m - n ≠ 0 := by omega
  have hz := congrArg (originParameterAugmentation W) hmul
  simp only [map_mul, map_pow, originParameterAugmentation_U,
    zero_pow hexp, mul_zero] at hz
  exact hs.mul_left_cancel (by simpa only [mul_zero] using! hz.symm)

theorem coeff_mul_affineX_hasOriginPoleNear_one_iff (a : A) :
    HasOriginPoleNear W
      (algebraMap A (AffineCoordinateRing W) a * affineX W) 1 ↔ a = 0 := by
  constructor
  · intro h
    have he : puncturedOriginAffine W
        (algebraMap A (AffineCoordinateRing W) a * affineX W) * puncturedOriginU W ^ 2 =
        puncturedOriginMap W
          (originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) * originParameterD W) := by
      rw [map_mul, puncturedOriginAffine_base, mul_assoc,
        puncturedOriginAffine_X_mul_U_sq, map_mul]
      rfl
    have hz := hasOriginPoleNear_augmentation_eq_zero_of_lt W h (by decide : 1 < 2) he
    simpa only [map_mul, originParameterAugmentation_base,
      originParameterAugmentation_D, mul_one] using hz
  · intro ha
    exact hasOriginPoleAtMost_near W
      ((coeff_mul_affineX_hasOriginPoleAtMost_one_iff W a).mpr ha)

theorem coeff_mul_affineY_hasOriginPoleNear_two_iff (a : A) :
    HasOriginPoleNear W
      (algebraMap A (AffineCoordinateRing W) a * affineY W) 2 ↔ a = 0 := by
  constructor
  · intro h
    have he : puncturedOriginAffine W
        (algebraMap A (AffineCoordinateRing W) a * affineY W) * puncturedOriginU W ^ 3 =
        puncturedOriginMap W
          (originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) * originParameterD W) := by
      rw [map_mul, puncturedOriginAffine_base, mul_assoc,
        puncturedOriginAffine_Y_mul_U_cube, map_mul]
      rfl
    have hz := hasOriginPoleNear_augmentation_eq_zero_of_lt W h (by decide : 2 < 3) he
    simpa only [map_mul, originParameterAugmentation_base,
      originParameterAugmentation_D, mul_one] using hz
  · intro ha
    exact hasOriginPoleAtMost_near W
      ((coeff_mul_affineY_hasOriginPoleAtMost_two_iff W a).mpr ha)

end VasiuICM.WeierstrassCubic
