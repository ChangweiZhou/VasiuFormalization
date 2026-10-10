import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltrationMonomial
import Mathlib.Data.Finset.Max

/-! # Distinct finite monomial weights cannot cancel at the origin

Clearing a finite sum of original affine monomials at its largest weight
leaves precisely its highest coefficient under the actual augmentation.
Consequently a sum with distinct weights and nonzero coefficients has a
pole bound exactly when every one of its monomials has that bound. No
integrality, reducedness, valuation, or coordinate change is assumed.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
open scoped BigOperators
universe u v
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable {ι : Type v} (s : Finset ι) (c : ι → A) (i j : ι → ℕ)

/-- A bundled ring-hom sum formula proved without a hom-class search. -/
theorem originPoleMap_sum {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (v : ι → R) (t : Finset ι) :
    F (∑ k ∈ t, v k) = ∑ k ∈ t, F (v k) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero]
  | @insert k t hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, map_add, ih]

/-- The numerator obtained by clearing each original monomial to exponent m. -/
def originPoleFiniteNumerator (m : ℕ) : OriginParameterRing W :=
  ∑ k ∈ s, originPoleMonomialNumerator W (c k) (i k) (j k) *
    originParameterU W ^ (m - (2 * i k + 3 * j k))

theorem affinePoleFinite_clear (m : ℕ)
    (hm : ∀ k ∈ s, 2 * i k + 3 * j k ≤ m) :
    puncturedOriginAffine W
        (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
          affinePoleMonomial W (i k) (j k)) * puncturedOriginU W ^ m =
      puncturedOriginMap W (originPoleFiniteNumerator W s c i j m) := by
  classical
  rw [originPoleMap_sum (puncturedOriginAffine W), Finset.sum_mul]
  unfold originPoleFiniteNumerator
  rw [originPoleMap_sum (puncturedOriginMap W)]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    puncturedOriginAffine W
        (algebraMap A (AffineCoordinateRing W) (c k) *
          affinePoleMonomial W (i k) (j k)) * puncturedOriginU W ^ m =
        (puncturedOriginAffine W
          (algebraMap A (AffineCoordinateRing W) (c k) *
            affinePoleMonomial W (i k) (j k)) *
          puncturedOriginU W ^ (2 * i k + 3 * j k)) *
            puncturedOriginU W ^ (m - (2 * i k + 3 * j k)) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hm k hk)]
    _ = puncturedOriginMap W
        (originPoleMonomialNumerator W (c k) (i k) (j k)) *
          puncturedOriginU W ^ (m - (2 * i k + 3 * j k)) := by
      rw [coeff_affinePoleMonomial_clear]
    _ = puncturedOriginMap W
        (originPoleMonomialNumerator W (c k) (i k) (j k) *
          originParameterU W ^ (m - (2 * i k + 3 * j k))) := by
      rw [map_mul, map_pow]
      rfl

/-- The unique highest term survives with its original base coefficient. -/
theorem originPoleFiniteNumerator_augmentation (k₀ : ι) (hk₀ : k₀ ∈ s)
    (hlt : ∀ k ∈ s, k ≠ k₀ →
      2 * i k + 3 * j k < 2 * i k₀ + 3 * j k₀) :
    originParameterAugmentation W
      (originPoleFiniteNumerator W s c i j (2 * i k₀ + 3 * j k₀)) = c k₀ := by
  classical
  unfold originPoleFiniteNumerator
  rw [originPoleMap_sum (originParameterAugmentation W)]
  calc
    (∑ k ∈ s, originParameterAugmentation W
      (originPoleMonomialNumerator W (c k) (i k) (j k) *
        originParameterU W ^
          ((2 * i k₀ + 3 * j k₀) - (2 * i k + 3 * j k)))) =
        originParameterAugmentation W
          (originPoleMonomialNumerator W (c k₀) (i k₀) (j k₀) *
            originParameterU W ^
              ((2 * i k₀ + 3 * j k₀) - (2 * i k₀ + 3 * j k₀))) := by
      apply Finset.sum_eq_single k₀
      · intro k hk hne
        have hexp : (2 * i k₀ + 3 * j k₀) - (2 * i k + 3 * j k) ≠ 0 := by
          have := hlt k hk hne
          omega
        simp only [map_mul, map_pow, originParameterAugmentation_U,
          zero_pow hexp, mul_zero]
      · intro hnot
        exact False.elim (hnot hk₀)
    _ = c k₀ := by
      rw [Nat.sub_self, pow_zero, mul_one, originPoleMonomialNumerator_augmentation]

/-- A proposed lower bound forces the unique highest coefficient to vanish. -/
theorem affinePoleFinite_highest_coefficient_eq_zero
    (k₀ : ι) (hk₀ : k₀ ∈ s)
    (hlt : ∀ k ∈ s, k ≠ k₀ →
      2 * i k + 3 * j k < 2 * i k₀ + 3 * j k₀)
    (n : ℕ) (hn : n < 2 * i k₀ + 3 * j k₀)
    (hf : HasOriginPoleAtMost W
      (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
        affinePoleMonomial W (i k) (j k)) n) :
    c k₀ = 0 := by
  classical
  have hm : ∀ k ∈ s, 2 * i k + 3 * j k ≤ 2 * i k₀ + 3 * j k₀ := by
    intro k hk
    by_cases heq : k = k₀
    · subst k
      exact le_rfl
    · exact (hlt k hk heq).le
  have ha := hasOriginPoleAtMost_augmentation_eq_zero_of_lt W hf hn
    (affinePoleFinite_clear W s c i j _ hm)
  rw [originPoleFiniteNumerator_augmentation W s c i j k₀ hk₀ hlt] at ha
  exact ha

theorem affinePoleFinite_hasOriginPoleAtMost (n : ℕ)
    (hn : ∀ k ∈ s, 2 * i k + 3 * j k ≤ n) :
    HasOriginPoleAtMost W
      (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
        affinePoleMonomial W (i k) (j k)) n :=
  ⟨originPoleFiniteNumerator W s c i j n,
    (affinePoleFinite_clear W s c i j n hn).symm⟩

/-- Finite sums with pairwise distinct weights have exactly their expected
pole bounds. The nonzero coefficient hypothesis is tested in A itself. -/
theorem affinePoleFinite_hasOriginPoleAtMost_iff
    (hc : ∀ k ∈ s, c k ≠ 0)
    (hinj : ∀ k ∈ s, ∀ l ∈ s,
      2 * i k + 3 * j k = 2 * i l + 3 * j l → k = l) (n : ℕ) :
    HasOriginPoleAtMost W
      (∑ k ∈ s, algebraMap A (AffineCoordinateRing W) (c k) *
        affinePoleMonomial W (i k) (j k)) n ↔
      ∀ k ∈ s, 2 * i k + 3 * j k ≤ n := by
  classical
  constructor
  · intro hf k hk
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
    exact hc l hl
      (affinePoleFinite_highest_coefficient_eq_zero W s c i j l hl hlt n hnl hf)
  · exact affinePoleFinite_hasOriginPoleAtMost W s c i j n

end VasiuICM.WeierstrassCubic
