import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic

/-! # The unique unit scale determined by its square and cube

If unit coefficients b and c satisfy c² = b³, the unit c/b has square b
and cube c. The two powers determine that unit uniquely over every
commutative ring, including rings with nilpotents and zero divisors.

Source-only: this new module has not yet been compiler-checked.
-/

namespace VasiuICM.WeierstrassCubic

theorem existsUnique_unit_square_cube {A : Type*} [CommRing A]
    (b c : A) (hb : IsUnit b) (hc : IsUnit c) (hbc : c ^ 2 = b ^ 3) :
    ∃! u : Aˣ, (u : A) ^ 2 = b ∧ (u : A) ^ 3 = c := by
  obtain ⟨b₀, rfl⟩ := hb
  obtain ⟨c₀, rfl⟩ := hc
  have hbc₀ : c₀ ^ 2 = b₀ ^ 3 := Units.ext hbc
  let u : Aˣ := c₀ * b₀⁻¹
  have hu2 : u ^ 2 = b₀ := by
    change (c₀ * b₀⁻¹) ^ 2 = b₀
    rw [mul_pow, hbc₀]
    calc
      b₀ ^ 3 * (b₀⁻¹) ^ 2 = b₀ * (b₀ ^ 2 * (b₀⁻¹) ^ 2) := by
        rw [pow_succ]
        ac_rfl
      _ = b₀ * (b₀ * b₀⁻¹) ^ 2 := by rw [mul_pow]
      _ = b₀ := by simp
  have hu3 : u ^ 3 = c₀ := by
    rw [pow_succ u 2, hu2]
    change b₀ * (c₀ * b₀⁻¹) = c₀
    calc
      b₀ * (c₀ * b₀⁻¹) = c₀ * (b₀ * b₀⁻¹) := by ac_rfl
      _ = c₀ := by simp
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg (fun v : Aˣ => (v : A)) hu2
  · exact congrArg (fun v : Aˣ => (v : A)) hu3
  · intro v hv
    have hv2 : v ^ 2 = b₀ := Units.ext hv.1
    have hv3 : v ^ 3 = c₀ := Units.ext hv.2
    change v = c₀ * b₀⁻¹
    apply eq_mul_inv_iff_mul_eq.mpr
    calc
      v * b₀ = v * v ^ 2 := by rw [hv2]
      _ = v ^ 3 := (pow_succ' v 2).symm
      _ = c₀ := hv3

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.existsUnique_unit_square_cube
