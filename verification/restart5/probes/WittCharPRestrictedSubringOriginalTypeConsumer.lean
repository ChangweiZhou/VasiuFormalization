import RequestProject.Reuse.WittCharPRestrictedSubring
noncomputable section
universe uA uB uK uL
namespace RestrictedCharPOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
def consume_wittCharPRestrictedSubring (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) : Subring (WittVector p A) := by
  exact VasiuICM.wittCharPRestrictedSubring p A k ρ hρ N hN

theorem consume_wittCharPRestrictedSubring_mem_iff
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN ↔
      ∃ M : ℕ, ∀ i ≥ M,
        (w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w)).coeff i = 0 := by
  exact VasiuICM.wittCharPRestrictedSubring_mem_iff p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedSubring_map_mem
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : WittVector p A) (hw : w ∈ wittCharPRestrictedSubring p A k ρA hA N hN) :
    WittVector.map f w ∈ wittCharPRestrictedSubring p B l ρB hB M hM := by
  exact VasiuICM.wittCharPRestrictedSubring_map_mem p A k B l ρA hA ρB hB N M hN hM f t hft w hw

def consume_wittCharPRestrictedMap
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA) :
    wittCharPRestrictedSubring p A k ρA hA N hN →+*
      wittCharPRestrictedSubring p B l ρB hB M hM := by
  exact VasiuICM.wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft

theorem consume_wittCharPRestrictedMap_coe
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : wittCharPRestrictedSubring p A k ρA hA N hN) :
    (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w : WittVector p B) =
      WittVector.map f (w : WittVector p A) := by
  exact VasiuICM.wittCharPRestrictedMap_coe p A k B l ρA hA ρB hB N M hN hM f t hft w

end RestrictedCharPOriginalConsumer
