import RequestProject.Reuse.WittCharPResidueSectionNaturality
noncomputable section
universe uA uB uK uL
namespace WittNaturalityOriginalConsumer
open VasiuICM
theorem consume_wittCharP_perfectLift_unique
    (p : ℕ) [Fact p.Prime]
    (B : Type uB) [CommRing B] [CharP B p]
    (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
    (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
    (ρ : B →+* l) (M : ℕ) (hM : (RingHom.ker ρ) ^ M = ⊥)
    (s t : WittVector p k →+* WittVector p B)
    (hs : ∀ x, s (WittVector.frobenius x) = WittVector.frobenius (s x))
    (ht : ∀ x, t (WittVector.frobenius x) = WittVector.frobenius (t x))
    (hres : (WittVector.map ρ).comp s = (WittVector.map ρ).comp t) : s = t := by
  exact VasiuICM.wittCharP_perfectLift_unique p B k l ρ M hM s t hs ht hres

theorem consume_wittCharPResidueSection_naturality
    (p : ℕ) [Fact p.Prime]
    (A : Type uA) [CommRing A] [CharP A p]
    (B : Type uB) [CommRing B] [CharP B p]
    (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
    (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA) :
    (WittVector.map f).comp (wittCharPResidueSection p A k ρA hA N hN) =
      (wittCharPResidueSection p B l ρB hB M hM).comp (WittVector.map t) := by
  exact VasiuICM.wittCharPResidueSection_naturality p A B k l ρA hA ρB hB N M hN hM f t hft

end WittNaturalityOriginalConsumer
