import RequestProject.Vasiu.WeierstrassCubicOriginPoleOrders

/-! # Clearing original affine monomials at the actual origin

Every original monomial x^i y^j has the explicit numerator d^(i+j) after
multiplication by U^(2*i+3*j). Its coefficient is recovered by the actual
origin augmentation. These statements hold over an arbitrary commutative
coefficient ring, including nonreduced rings.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem hasOriginPoleAtMost_mono {f : AffineCoordinateRing W} {m n : ℕ}
    (hf : HasOriginPoleAtMost W f m) (hmn : m ≤ n) :
    HasOriginPoleAtMost W f n := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨g * originParameterU W ^ (n - m), ?_⟩
  calc
    puncturedOriginMap W (g * originParameterU W ^ (n - m)) =
        puncturedOriginMap W g * puncturedOriginU W ^ (n - m) := by
      rw [map_mul, map_pow]
      rfl
    _ = (puncturedOriginAffine W f * puncturedOriginU W ^ m) *
        puncturedOriginU W ^ (n - m) := by rw [hg]
    _ = puncturedOriginAffine W f * puncturedOriginU W ^ n := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]

theorem zero_hasOriginPoleAtMost (n : ℕ) :
    HasOriginPoleAtMost W 0 n := by
  refine ⟨0, ?_⟩
  rw [map_zero, map_zero]
  exact (zero_mul (puncturedOriginU W ^ n)).symm

theorem hasOriginPoleAtMost_add {f g : AffineCoordinateRing W} {n : ℕ}
    (hf : HasOriginPoleAtMost W f n) (hg : HasOriginPoleAtMost W g n) :
    HasOriginPoleAtMost W (f + g) n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  rw [map_add, ha, hb, map_add, add_mul]

/-- Clearing at any strictly larger exponent forces zero augmentation. -/
theorem hasOriginPoleAtMost_augmentation_eq_zero_of_lt
    {f : AffineCoordinateRing W} {n m : ℕ}
    (hf : HasOriginPoleAtMost W f n) (hnm : n < m)
    {g : OriginParameterRing W}
    (hg : puncturedOriginAffine W f * puncturedOriginU W ^ m =
      puncturedOriginMap W g) :
    originParameterAugmentation W g = 0 := by
  have hpred : n ≤ m - 1 := by omega
  have hsucc : m - 1 + 1 = m := by omega
  apply hasOriginPoleAtMost_augmentation_eq_zero W
    (hasOriginPoleAtMost_mono W hf hpred)
  simpa only [hsucc] using! hg

/-- A monomial in the original affine quotient, before any coordinate change. -/
def affinePoleMonomial (i j : ℕ) : AffineCoordinateRing W :=
  affineX W ^ i * affineY W ^ j

/-- Its coefficient-sensitive regular numerator on the constructed D(d). -/
def originPoleMonomialNumerator (a : A) (i j : ℕ) : OriginParameterRing W :=
  originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) *
    originParameterD W ^ (i + j)

theorem affinePoleMonomial_clear (i j : ℕ) :
    puncturedOriginAffine W (affinePoleMonomial W i j) *
        puncturedOriginU W ^ (2 * i + 3 * j) =
      puncturedOriginD W ^ (i + j) := by
  simp only [affinePoleMonomial, map_mul, map_pow]
  calc
    (puncturedOriginAffine W (affineX W) ^ i *
        puncturedOriginAffine W (affineY W) ^ j) *
        puncturedOriginU W ^ (2 * i + 3 * j) =
        (puncturedOriginAffine W (affineX W) * puncturedOriginU W ^ 2) ^ i *
          (puncturedOriginAffine W (affineY W) * puncturedOriginU W ^ 3) ^ j := by
      simp only [pow_add, pow_mul, mul_pow]
      ring
    _ = puncturedOriginD W ^ i * puncturedOriginD W ^ j := by
      rw [puncturedOriginAffine_X_mul_U_sq, puncturedOriginAffine_Y_mul_U_cube]
    _ = puncturedOriginD W ^ (i + j) := (pow_add _ _ _).symm

theorem coeff_affinePoleMonomial_clear (a : A) (i j : ℕ) :
    puncturedOriginAffine W
        (algebraMap A (AffineCoordinateRing W) a * affinePoleMonomial W i j) *
        puncturedOriginU W ^ (2 * i + 3 * j) =
      puncturedOriginMap W (originPoleMonomialNumerator W a i j) := by
  rw [map_mul, puncturedOriginAffine_base, mul_assoc, affinePoleMonomial_clear]
  simp only [originPoleMonomialNumerator, map_mul, map_pow]
  rfl

@[simp] theorem originPoleMonomialNumerator_augmentation (a : A) (i j : ℕ) :
    originParameterAugmentation W (originPoleMonomialNumerator W a i j) = a := by
  simp only [originPoleMonomialNumerator, map_mul, map_pow,
    originParameterAugmentation_base, originParameterAugmentation_D, one_pow, mul_one]

theorem coeff_affinePoleMonomial_hasOriginPoleAtMost (a : A) (i j : ℕ) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) a * affinePoleMonomial W i j)
      (2 * i + 3 * j) :=
  ⟨originPoleMonomialNumerator W a i j, (coeff_affinePoleMonomial_clear W a i j).symm⟩

/-- No nonzero coefficient can lower a monomial's weight, even if nilpotent. -/
theorem coeff_affinePoleMonomial_hasOriginPoleAtMost_iff
    (a : A) (i j n : ℕ) (hn : n < 2 * i + 3 * j) :
    HasOriginPoleAtMost W
      (algebraMap A (AffineCoordinateRing W) a * affinePoleMonomial W i j) n ↔
      a = 0 := by
  constructor
  · intro h
    have ha := hasOriginPoleAtMost_augmentation_eq_zero_of_lt W h hn
      (coeff_affinePoleMonomial_clear W a i j)
    simpa only [originPoleMonomialNumerator_augmentation] using! ha
  · intro ha
    subst a
    have hzero : algebraMap A (AffineCoordinateRing W) 0 *
        affinePoleMonomial W i j = 0 := by
      rw [map_zero]
      exact zero_mul (affinePoleMonomial W i j)
    rw [hzero]
    exact zero_hasOriginPoleAtMost W n

end VasiuICM.WeierstrassCubic
