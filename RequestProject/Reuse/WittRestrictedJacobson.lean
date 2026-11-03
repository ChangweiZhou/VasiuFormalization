import RequestProject.Reuse.WittRestrictedLocalRing
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Jacobson.Ideal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "B" => wittFinTwoRestrictedSubring p k
local instance restrictedLocal : IsLocalRing B := wittRestricted_isLocalRing p k

theorem wittRestricted_residue_kernel :
    RingHom.ker (wittRestrictedResidue p k) = IsLocalRing.maximalIdeal B := by
  apply le_antisymm
  · intro x hx
    change ¬ IsUnit x
    intro hu
    have he := hu.map (wittRestrictedResidue p k)
    change wittRestrictedResidue p k x = 0 at hx
    rw [hx] at he
    exact not_isUnit_zero he
  · intro x hx
    change wittRestrictedResidue p k x = 0
    by_contra hn
    exact hx (wittRestricted_isUnit_of_residue_ne_zero p k x hn)

theorem wittRestricted_kernel_prime_le_jacobson :
    RingHom.ker (wittRestrictedConstantCoeff p k) ⊔ Ideal.span {(p:B)} ≤ Ring.jacobson B := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← wittRestricted_residue_kernel]
  apply sup_le
  · intro x hx
    change wittLinearQuotientResidue p k (wittRestrictedConstantCoeff p k x)=0
    change wittRestrictedConstantCoeff p k x = 0 at hx
    rw [hx,map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    have he : x=(p:B) := Set.mem_singleton_iff.mp hx
    subst x
    change wittRestrictedResidue p k (p:B)=0
    simp

end VasiuICM
