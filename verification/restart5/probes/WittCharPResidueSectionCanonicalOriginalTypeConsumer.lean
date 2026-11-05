import RequestProject.Reuse.WittCharPResidueSectionCanonical
noncomputable section
universe uA uK
namespace WittCanonicalOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

theorem consume_wittCharPResidueSection_frobenius
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (x : WittVector p k) :
    wittCharPResidueSection p A k ρ hρ N hN (WittVector.frobenius x) =
      WittVector.frobenius (wittCharPResidueSection p A k ρ hρ N hN x) := by
  exact VasiuICM.wittCharPResidueSection_frobenius p A k ρ hρ N hN x

theorem consume_wittCharPResidueSection_unique
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (hF : ∀ x, s (WittVector.frobenius x) = WittVector.frobenius (s x)) :
    s = wittCharPResidueSection p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPResidueSection_unique p A k ρ hρ N hN s hs hF

theorem consume_wittCharPResidueSection_exponent_independent
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N M : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (hM : (RingHom.ker ρ) ^ M = ⊥) :
    wittCharPResidueSection p A k ρ hρ N hN =
      wittCharPResidueSection p A k ρ hρ M hM := by
  exact VasiuICM.wittCharPResidueSection_exponent_independent p A k ρ hρ N M hN hM

end WittCanonicalOriginalConsumer
