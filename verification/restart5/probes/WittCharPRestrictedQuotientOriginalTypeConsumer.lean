import RequestProject.Reuse.WittCharPRestrictedQuotient

/-! The native zero-head quotient of the canonical characteristic-p restricted Witt ring. -/
noncomputable section
universe uA uK
namespace CharPQuotientOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "δ" => wittCharPResidueSection p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

theorem consume_wittCharPResidueSection_head (x : WittVector p k) :
    ρ ((δ x).coeff 0) = x.coeff 0 := by
  exact VasiuICM.wittCharPResidueSection_head p A k ρ hρ N hN x

def consume_wittCharPRestrictedHeadLift (a : A) : B := by
  exact VasiuICM.wittCharPRestrictedHeadLift p A k ρ hρ N hN a

theorem consume_wittCharPRestrictedHeadLift_coe (a : A) :
    (wittCharPRestrictedHeadLift p A k ρ hρ N hN a : WittVector p A) =
      δ (WittVector.teichmuller p (ρ a)) +
        WittVector.teichmuller p (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0) := by
  exact VasiuICM.wittCharPRestrictedHeadLift_coe p A k ρ hρ N hN a

theorem consume_wittCharPRestrictedHeadLift_head (a : A) :
    wittCharPRestrictedConstantCoeff p A k ρ hρ N hN
      (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) = a := by
  exact VasiuICM.wittCharPRestrictedHeadLift_head p A k ρ hρ N hN a

theorem consume_wittCharPRestrictedConstantCoeff_surjective :
    Function.Surjective (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN) := by
  exact VasiuICM.wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ N hN

def consume_wittCharPRestrictedQuotientEquiv : B ⧸ I ≃+* A := by
  exact VasiuICM.wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN

theorem consume_wittCharPRestrictedQuotientEquiv_mk (w : B) :
    wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN (Ideal.Quotient.mk I w) =
      wittCharPRestrictedConstantCoeff p A k ρ hρ N hN w := by
  exact VasiuICM.wittCharPRestrictedQuotientEquiv_mk p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedQuotientEquiv_symm (a : A) :
    (wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN).symm a =
      Ideal.Quotient.mk I (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) := by
  exact VasiuICM.wittCharPRestrictedQuotientEquiv_symm p A k ρ hρ N hN a

end CharPQuotientOriginalConsumer
