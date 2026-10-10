import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltration
import RequestProject.Vasiu.WeierstrassCubicOriginPoleNeighborhood

/-! # Shrinking around the origin does not change the affine pole filtration

An extra clearing denominator with unit origin augmentation cannot remove
the highest coefficient of an original affine function. Consequently the
near-origin and fixed-D(d) pole conditions coincide for every pole bound,
over arbitrary commutative coefficient rings.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial WeierstrassCubicYChart
open scoped BigOperators
universe u v
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem affinePoleFinite_hasOriginPoleNear_iff_atMost
    {ι : Type v} (s : Finset ι) (c : ι → A) (i j : ι → ℕ)
    (hc : ∀ k ∈ s, c k ≠ 0)
    (hinj : ∀ k ∈ s, ∀ l ∈ s,
      2 * i k + 3 * j k = 2 * i l + 3 * j l → k = l) (n : ℕ) :
    HasOriginPoleNear W
      (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
        affinePoleMonomial W (i k) (j k)) n ↔
    HasOriginPoleAtMost W
      (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
        affinePoleMonomial W (i k) (j k)) n := by
  classical
  constructor
  · intro hf
    apply affinePoleFinite_hasOriginPoleAtMost W s c i j n
    intro k hk
    by_contra hkn
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image s
      (fun t => 2 * i t + 3 * j t) ⟨k, hk⟩
    have hlt : ∀ t ∈ s, t ≠ l → 2 * i t + 3 * j t < 2 * i l + 3 * j l := by
      intro t ht hne
      apply lt_of_le_of_ne (hmax t ht)
      intro heq
      exact hne (hinj t ht l hl heq)
    have hnl : n < 2 * i l + 3 * j l := by
      have hkl := hmax k hk
      omega
    have ha := hasOriginPoleNear_augmentation_eq_zero_of_lt W hf hnl
      (affinePoleFinite_clear W s c i j _ hmax)
    rw [originPoleFiniteNumerator_augmentation W s c i j l hl hlt] at ha
    exact hc l hl ha
  · exact hasOriginPoleAtMost_near W

theorem affinePolynomialPair_hasOriginPoleNear_iff_atMost (p q : A[X]) (n : ℕ) :
    HasOriginPoleNear W (affinePolynomialPair W p q) n ↔
      HasOriginPoleAtMost W (affinePolynomialPair W p q) n := by
  classical
  simp only [affinePolynomialPair_eq_poleSum]
  apply affinePoleFinite_hasOriginPoleNear_iff_atMost W
  · intro k hk
    cases k with
    | inl k =>
        exact Polynomial.mem_support_iff.mp (Finset.inl_mem_disjSum.mp hk)
    | inr k =>
        exact Polynomial.mem_support_iff.mp (Finset.inr_mem_disjSum.mp hk)
  · intro k _ l _ h
    exact affinePairPoleWeight_injective h

/-- For original affine functions the pole condition is independent of any
further principal shrinking whose denominator is invertible on the origin. -/
theorem hasOriginPoleNear_iff_atMost (f : AffineCoordinateRing W) (n : ℕ) :
    HasOriginPoleNear W f n ↔ HasOriginPoleAtMost W f n := by
  obtain ⟨⟨p, q⟩, hpq⟩ := exists_affinePolynomialPair W f
  change affinePolynomialPair W p q = f at hpq
  rw [← hpq]
  exact affinePolynomialPair_hasOriginPoleNear_iff_atMost W p q n

theorem hasOriginPoleNear_two_iff (f : AffineCoordinateRing W) :
    HasOriginPoleNear W f 2 ↔ ∃ a b : A,
      f = algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W := by
  rw [hasOriginPoleNear_iff_atMost, hasOriginPoleAtMost_two_iff]

theorem hasOriginPoleNear_three_iff (f : AffineCoordinateRing W) :
    HasOriginPoleNear W f 3 ↔ ∃ a b c : A,
      f = algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W +
        algebraMap A (AffineCoordinateRing W) c * affineY W := by
  rw [hasOriginPoleNear_iff_atMost, hasOriginPoleAtMost_three_iff]

end VasiuICM.WeierstrassCubic
