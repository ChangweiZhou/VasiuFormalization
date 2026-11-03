import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import RequestProject.Reuse.PrincipalLocalFiniteMultiplicity
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A : Type*) [CommRing A] [IsLocalRing A] [CharZero A]
variable (p : ℕ) (hp : p ≠ 0) (hm : maximalIdeal A = Ideal.span {(p : A)})
variable [IsHausdorff (maximalIdeal A) A]

include hp hm in
theorem principalLocal_charZero_domain : IsDomain A := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr
  refine ⟨?_, inferInstance⟩
  constructor
  intro x y hxy
  by_contra h
  push_neg at h
  obtain ⟨n, u, hu, hx⟩ := principalLocal_pow_mul_unit A (p : A) hm x h.1
  obtain ⟨m, v, hv, hy⟩ := principalLocal_pow_mul_unit A (p : A) hm y h.2
  have heq : x * y = (p : A) ^ (n + m) * (u * v) := by
    rw [hx, hy, pow_add]
    ring
  rw [heq] at hxy
  have hz : (p : A) ^ (n + m) = 0 := (hu.mul hv).mul_left_eq_zero.mp hxy
  have hnz : (p : A) ^ (n + m) ≠ 0 := by
    rw [← Nat.cast_pow]
    exact_mod_cast pow_ne_zero (n + m) hp
  exact hnz hz
end VasiuICM
#print axioms VasiuICM.principalLocal_charZero_domain
