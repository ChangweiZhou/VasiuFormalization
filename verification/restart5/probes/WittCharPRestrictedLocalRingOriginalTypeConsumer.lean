import RequestProject.Reuse.WittCharPRestrictedLocalRing
noncomputable section
universe uA uK
namespace CharPLocalOriginalConsumer
open VasiuICM
theorem consume_wittTest_isUnit_iff_residue
    (A : Type uA) [CommRing A] (k : Type uK) [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (a : A) :
    IsUnit a ↔ ρ a ≠ 0 := by
  exact VasiuICM.wittTest_isUnit_iff_residue A k ρ hρ N hN a

theorem consume_wittTest_isLocalRing
    (A : Type uA) [CommRing A] (k : Type uK) [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) : IsLocalRing A := by
  exact VasiuICM.wittTest_isLocalRing A k ρ hρ N hN

variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN

def consume_wittCharPRestrictedResidue : B →+* k := by
  exact VasiuICM.wittCharPRestrictedResidue p A k ρ hρ N hN

theorem consume_wittCharPRestricted_isUnit_iff_residue (w : B) :
    IsUnit w ↔ wittCharPRestrictedResidue p A k ρ hρ N hN w ≠ 0 := by
  exact VasiuICM.wittCharPRestricted_isUnit_iff_residue p A k ρ hρ N hN w

theorem consume_wittCharPRestricted_isLocalRing : IsLocalRing B := by
  exact VasiuICM.wittCharPRestricted_isLocalRing p A k ρ hρ N hN

end CharPLocalOriginalConsumer
