import RequestProject.Reuse.PrincipalLocalFiniteMultiplicity
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
variable (p : ℕ) (hm : maximalIdeal A = Ideal.span {(p : A)})
variable [IsHausdorff (maximalIdeal A) A]

include hm in
theorem principalLocal_natPowersMap_injective (f : A →+* B)
    (hnonzero : ∀ n : ℕ, (p : B) ^ n ≠ 0) : Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  change f z = 0 at hz
  by_contra hn
  obtain ⟨n, u, hu, heq⟩ := principalLocal_pow_mul_unit A (p : A) hm z hn
  have hnz := hnonzero n
  have hfu := hu.map f
  rw [heq, map_mul, map_pow, map_natCast] at hz
  exact hnz ((hfu.mul_left_eq_zero).mp hz)
end VasiuICM
#print axioms VasiuICM.principalLocal_natPowersMap_injective
