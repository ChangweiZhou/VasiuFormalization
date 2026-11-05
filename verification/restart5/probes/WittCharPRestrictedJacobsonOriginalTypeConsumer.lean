import RequestProject.Reuse.WittCharPRestrictedJacobson
noncomputable section
universe uA uK
namespace CharPJacobsonOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "head" => wittCharPRestrictedConstantCoeff p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

theorem consume_wittCharPRestricted_isUnit_iff_head (w : B) :
    IsUnit w ↔ IsUnit (head w) := by
  exact VasiuICM.wittCharPRestricted_isUnit_iff_head p A k ρ hρ N hN w

theorem consume_wittCharPRestricted_prime_mem_kernel : (p : B) ∈ I := by
  exact VasiuICM.wittCharPRestricted_prime_mem_kernel p A k ρ hρ N hN

theorem consume_wittCharPRestricted_kernel_le_jacobson : I ≤ Ring.jacobson B := by
  exact VasiuICM.wittCharPRestricted_kernel_le_jacobson p A k ρ hρ N hN

theorem consume_wittCharPRestricted_kernel_prime_join : I ⊔ Ideal.span {(p : B)} = I := by
  exact VasiuICM.wittCharPRestricted_kernel_prime_join p A k ρ hρ N hN

theorem consume_wittCharPRestricted_kernel_prime_le_jacobson :
    I ⊔ Ideal.span {(p : B)} ≤ Ring.jacobson B := by
  exact VasiuICM.wittCharPRestricted_kernel_prime_le_jacobson p A k ρ hρ N hN

end CharPJacobsonOriginalConsumer
