import RequestProject.Reuse.WittCharPResidueSection
noncomputable section
universe uA uK
namespace WittCharPSectionOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

theorem consume_wittResidueKernel_frobeniusPower_zero (ρ : A →+* k)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : WittVector p A) (hw : WittVector.map ρ w = 0) :
    ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w = 0 := by
  exact VasiuICM.wittResidueKernel_frobeniusPower_zero p A k ρ N hN w hw

def consume_wittResidueFrobeniusDesc (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    WittVector p k →+* WittVector p A := by
  exact VasiuICM.wittResidueFrobeniusDesc p A k ρ hρ N hN

theorem consume_wittResidueFrobeniusDesc_lift (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    wittResidueFrobeniusDesc p A k ρ hρ N hN (WittVector.map ρ w) =
      ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w := by
  exact VasiuICM.wittResidueFrobeniusDesc_lift p A k ρ hρ N hN w

theorem consume_wittResidue_frobeniusPower (ρ : A →+* k) (N : ℕ) (w : WittVector p A) :
    WittVector.map ρ (((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w) =
      ((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w) := by
  exact VasiuICM.wittResidue_frobeniusPower p A k ρ N w

def consume_wittCharPResidueSection (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    WittVector p k →+* WittVector p A := by
  exact VasiuICM.wittCharPResidueSection p A k ρ hρ N hN

theorem consume_wittCharPResidueSection_lift (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    wittCharPResidueSection p A k ρ hρ N hN
        (((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w)) =
      ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w := by
  exact VasiuICM.wittCharPResidueSection_lift p A k ρ hρ N hN w

theorem consume_wittCharPResidueSection_splitting (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    (WittVector.map ρ).comp (wittCharPResidueSection p A k ρ hρ N hN) =
      RingHom.id (WittVector p k) := by
  exact VasiuICM.wittCharPResidueSection_splitting p A k ρ hρ N hN

end WittCharPSectionOriginalConsumer
