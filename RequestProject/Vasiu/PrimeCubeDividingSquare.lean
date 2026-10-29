import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! The elementary divisibility step used after scaling a cuspidal equation:
a prime cube dividing a square forces the prime square to divide its root.
No valuation normalization or reduction conclusion is assumed. -/
namespace VasiuICM
variable {R : Type*} [CommRing R] [IsDomain R]

theorem prime_square_dvd_of_cube_dvd_square {π y : R} (hπ : Prime π)
    (h : π ^ 3 ∣ y ^ 2) : π ^ 2 ∣ y := by
  have h1 : π ∣ y := hπ.dvd_of_dvd_pow
    ((dvd_pow_self π (by decide : 3 ≠ 0)).trans h)
  obtain ⟨z, rfl⟩ := h1
  have h2 : π ^ 2 * π ∣ π ^ 2 * z ^ 2 := by
    convert h using 1 <;> ring
  have hz : π ∣ z ^ 2 :=
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)).mp h2
  obtain ⟨w, hw⟩ := hπ.dvd_of_dvd_pow hz
  refine ⟨w, ?_⟩
  rw [hw]
  ring

end VasiuICM
#print axioms VasiuICM.prime_square_dvd_of_cube_dvd_square
