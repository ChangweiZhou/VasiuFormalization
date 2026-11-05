import RequestProject.Reuse.WittCharPRestrictedOperators
noncomputable section
universe uA uB uK uL
namespace RestrictedOperatorsOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
theorem consume_wittCharPResidueSection_verschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (x : WittVector p k) :
    wittCharPResidueSection p A k ρ hρ N hN (WittVector.verschiebung x) =
      WittVector.verschiebung (wittCharPResidueSection p A k ρ hρ N hN x) := by
  exact VasiuICM.wittCharPResidueSection_verschiebung p A k ρ hρ N hN x

theorem consume_wittCharPRestrictedSubring_frobenius_mem
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A)
    (hw : w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN) :
    WittVector.frobenius w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPRestrictedSubring_frobenius_mem p A k ρ hρ N hN w hw

theorem consume_wittCharPRestrictedSubring_verschiebung_mem
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A)
    (hw : w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN) :
    WittVector.verschiebung w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPRestrictedSubring_verschiebung_mem p A k ρ hρ N hN w hw

def consume_wittCharPRestrictedFrobenius
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    wittCharPRestrictedSubring p A k ρ hρ N hN →+* wittCharPRestrictedSubring p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPRestrictedFrobenius p A k ρ hρ N hN

def consume_wittCharPRestrictedVerschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    wittCharPRestrictedSubring p A k ρ hρ N hN →+ wittCharPRestrictedSubring p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPRestrictedVerschiebung p A k ρ hρ N hN

theorem consume_wittCharPRestrictedFrobenius_coe
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    (wittCharPRestrictedFrobenius p A k ρ hρ N hN w : WittVector p A) =
      WittVector.frobenius (w : WittVector p A) := by
  exact VasiuICM.wittCharPRestrictedFrobenius_coe p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedVerschiebung_coe
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    (wittCharPRestrictedVerschiebung p A k ρ hρ N hN w : WittVector p A) =
      WittVector.verschiebung (w : WittVector p A) := by
  exact VasiuICM.wittCharPRestrictedVerschiebung_coe p A k ρ hρ N hN w

theorem consume_wittCharPRestricted_frobenius_verschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    wittCharPRestrictedFrobenius p A k ρ hρ N hN
        (wittCharPRestrictedVerschiebung p A k ρ hρ N hN w) = w * p ∧
      wittCharPRestrictedVerschiebung p A k ρ hρ N hN
        (wittCharPRestrictedFrobenius p A k ρ hρ N hN w) = w * p := by
  exact VasiuICM.wittCharPRestricted_frobenius_verschiebung p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedMap_operators
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : wittCharPRestrictedSubring p A k ρA hA N hN) :
    wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedFrobenius p A k ρA hA N hN w) =
      wittCharPRestrictedFrobenius p B l ρB hB M hM
        (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w) ∧
    wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedVerschiebung p A k ρA hA N hN w) =
      wittCharPRestrictedVerschiebung p B l ρB hB M hM
        (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w) := by
  exact VasiuICM.wittCharPRestrictedMap_operators p A k B l ρA hA ρB hB N M hN hM f t hft w

end RestrictedOperatorsOriginalConsumer
