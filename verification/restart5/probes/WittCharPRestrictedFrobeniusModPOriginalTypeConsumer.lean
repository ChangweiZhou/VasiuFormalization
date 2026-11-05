import RequestProject.Reuse.WittCharPRestrictedFrobeniusModP
noncomputable section
universe uA uK
namespace CharPModPOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "δ" => wittCharPResidueSection p A k ρ hρ N hN
local notation "F" => wittCharPRestrictedFrobenius p A k ρ hρ N hN
local notation "V" => wittCharPRestrictedVerschiebung p A k ρ hρ N hN

def consume_wittCharPRestrictedSection : WittVector p k →+* B := by
  exact VasiuICM.wittCharPRestrictedSection p A k ρ hρ N hN

def consume_wittCharPRestrictedIdealElement (v : WittVector p A)
    (hv : wittIdealRestricted p A (RingHom.ker ρ) v) : B := by
  exact VasiuICM.wittCharPRestrictedIdealElement p A k ρ hρ N hN v hv

theorem consume_wittCharPRestrictedSection_frobenius_mod (a : WittVector p k) :
    F (wittCharPRestrictedSection p A k ρ hρ N hN a) -
      (wittCharPRestrictedSection p A k ρ hρ N hN a) ^ p ∈ Ideal.span {(p : B)} := by
  exact VasiuICM.wittCharPRestrictedSection_frobenius_mod p A k ρ hρ N hN a

theorem consume_wittCharPRestricted_verschiebung_mul (x y : B) :
    V x * V y = (p : B) * V (x * y) := by
  exact VasiuICM.wittCharPRestricted_verschiebung_mul p A k ρ hρ N hN x y

theorem consume_wittCharPRestricted_frobenius_mod_p (w : B) :
    F w - w ^ p ∈ Ideal.span {(p : B)} := by
  exact VasiuICM.wittCharPRestricted_frobenius_mod_p p A k ρ hρ N hN w

end CharPModPOriginalConsumer
