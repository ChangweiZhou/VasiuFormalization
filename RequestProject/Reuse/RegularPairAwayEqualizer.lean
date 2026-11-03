import RequestProject.Reuse.RegularPairPoweredDenominator
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
namespace VasiuICM

/-- Scalar equalizer for the two literal localizations of a regular pair.
No chart is assumed injective and the two elements need not generate the unit ideal. -/
theorem regularPair_away_equalizer
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (u : Localization.Away x) (v : Localization.Away y)
    (hcompat :
      IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
        (P := Localization.Away (x * y)) x y u =
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away y)
        (P := Localization.Away (x * y)) y x v) :
    ∃! r : R, algebraMap R (Localization.Away x) r = u ∧
      algebraMap R (Localization.Away y) r = v := by
  obtain ⟨m, a, hu⟩ := IsLocalization.Away.surj x u
  obtain ⟨n, b, hv⟩ := IsLocalization.Away.surj y v
  have hu' := congrArg
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
      (P := Localization.Away (x * y)) x y) hu
  have hv' := congrArg
    (IsLocalization.Away.awayToAwayLeft (S := Localization.Away y)
      (P := Localization.Away (x * y)) y x) hv
  simp only [map_mul, map_pow, IsLocalization.Away.awayToAwayRight_eq] at hu'
  simp only [map_mul, map_pow, IsLocalization.Away.awayToAwayLeft_eq] at hv'
  have hclear : algebraMap R (Localization.Away (x * y)) (y ^ n * a) =
      algebraMap R (Localization.Away (x * y)) (x ^ m * b) := by
    simp only [map_mul, map_pow, ← hu', ← hv', hcompat]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (x * y) hclear
  have hnum : y ^ (n + k) * a = x ^ m * (y ^ k * b) := by
    apply hx.pow k
    change x ^ k * (y ^ (n + k) * a) = x ^ k * (x ^ m * (y ^ k * b))
    calc
      _ = (x * y) ^ k * (y ^ n * a) := by rw [mul_pow, pow_add]; simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = (x * y) ^ k * (x ^ m * b) := hk
      _ = _ := by rw [mul_pow]; simp only [mul_assoc, mul_comm, mul_left_comm]
  obtain ⟨r, hr, _⟩ := regularPair_powered_denominator_unique x y hx hy m (n + k) a (y ^ k * b) hnum
  have hrx : algebraMap R (Localization.Away x) r = u := by
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x m).mul_right_cancel
    calc
      algebraMap R (Localization.Away x) r * algebraMap R (Localization.Away x) x ^ m =
          algebraMap R (Localization.Away x) (x ^ m * r) := by rw [map_mul, map_pow]; simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = algebraMap R (Localization.Away x) a := congrArg _ hr.1.symm
      _ = u * algebraMap R (Localization.Away x) x ^ m := hu.symm
  have hry : algebraMap R (Localization.Away y) r = v := by
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away y) y (n + k)).mul_right_cancel
    calc
      algebraMap R (Localization.Away y) r * algebraMap R (Localization.Away y) y ^ (n + k) =
          algebraMap R (Localization.Away y) (y ^ (n + k) * r) := by rw [map_mul, map_pow]; simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = algebraMap R (Localization.Away y) (y ^ k * b) := congrArg _ hr.2.symm
      _ = algebraMap R (Localization.Away y) y ^ k * algebraMap R (Localization.Away y) b := by
        rw [map_mul, map_pow]
      _ = algebraMap R (Localization.Away y) y ^ k * (v * algebraMap R (Localization.Away y) y ^ n) := by rw [hv]
      _ = v * algebraMap R (Localization.Away y) y ^ (n + k) := by rw [pow_add]; simp only [mul_assoc, mul_comm, mul_left_comm]
  refine ⟨r, ⟨hrx, hry⟩, ?_⟩
  intro s hs
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq x (hs.1.trans hrx.symm)
  exact (hx.pow l) hl

end VasiuICM
#print axioms VasiuICM.regularPair_away_equalizer
