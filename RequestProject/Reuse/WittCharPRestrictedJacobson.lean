import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
import RequestProject.Reuse.WittSectionRestrictedInverse
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Jacobson.Ideal

/-! Native head-unit criterion and Jacobson containment for characteristic-p restricted Witt rings. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "head" => wittCharPRestrictedConstantCoeff p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

/-- Unit detection uses the native full-Witt inverse, then derived restricted inverse closure. -/
theorem wittCharPRestricted_isUnit_iff_head (w : B) :
    IsUnit w ↔ IsUnit (head w) := by
  constructor
  · intro hw
    exact hw.map head
  · intro hw
    obtain ⟨a, ha⟩ := hw
    have hcoeff : (w : WittVector p A).coeff 0 = (a : A) := ha.symm
    have hu : IsUnit (w : WittVector p A) := (WittVector.mkUnit hcoeff).isUnit
    exact wittSectionRestrictedSubring_isUnit p A k ρ
      (wittCharPResidueSection p A k ρ hρ N hN)
      (wittCharPResidueSection_splitting p A k ρ hρ N hN) w hu

theorem wittCharPRestricted_prime_mem_kernel : (p : B) ∈ I := by
  change head (p : B) = 0
  rw [map_natCast, CharP.cast_eq_zero A p]

theorem wittCharPRestricted_kernel_le_jacobson : I ≤ Ring.jacobson B := by
  intro z hz
  rw [← Ideal.jacobson_bot]
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  apply (wittCharPRestricted_isUnit_iff_head p A k ρ hρ N hN _).mpr
  have hzero : head z = 0 := hz
  rw [map_add, map_mul, map_one, hzero, zero_mul, zero_add]
  exact isUnit_one

theorem wittCharPRestricted_kernel_prime_join : I ⊔ Ideal.span {(p : B)} = I := by
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  intro x hx
  have he : x = (p : B) := Set.mem_singleton_iff.mp hx
  subst x
  exact wittCharPRestricted_prime_mem_kernel p A k ρ hρ N hN

theorem wittCharPRestricted_kernel_prime_le_jacobson :
    I ⊔ Ideal.span {(p : B)} ≤ Ring.jacobson B := by
  rw [wittCharPRestricted_kernel_prime_join]
  exact wittCharPRestricted_kernel_le_jacobson p A k ρ hρ N hN
end VasiuICM
