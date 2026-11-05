import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
noncomputable section
universe uA uK
namespace CharPDividedOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)
theorem consume_wittCharPRestrictedSubring_verschiebung_reflect
    (w : WittVector p A) (hw : WittVector.verschiebung w ∈ B) : w ∈ B := by
  exact VasiuICM.wittCharPRestrictedSubring_verschiebung_reflect p A k ρ hρ N hN w hw

def consume_wittCharPRestrictedConstantCoeff : B →+* A := by
  exact VasiuICM.wittCharPRestrictedConstantCoeff p A k ρ hρ N hN

def consume_wittCharPRestrictedKernelToFull (z : I) :
    RingHom.ker (WittVector.constantCoeff : WittVector p A →+* A) := by
  exact VasiuICM.wittCharPRestrictedKernelToFull p A k ρ hρ N hN z

theorem consume_wittCharPRestrictedKernelTail_mem (z : I) :
    wittKernelTail p A (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z) ∈ B := by
  exact VasiuICM.wittCharPRestrictedKernelTail_mem p A k ρ hρ N hN z

def consume_wittCharPRestrictedDividedFrobenius :
    I →ₛₗ[wittCharPRestrictedFrobenius p A k ρ hρ N hN] B := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN

theorem consume_wittCharPRestrictedDividedFrobenius_coe (z : I) :
    (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z : WittVector p A) =
      wittKernelDividedFrobenius p A
        (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z) := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_coe p A k ρ hρ N hN z

def consume_wittCharPRestrictedVElement (w : B) : I := by
  exact VasiuICM.wittCharPRestrictedVElement p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedDividedFrobenius_verschiebung (z : I) :
    wittCharPRestrictedVerschiebung p A k ρ hρ N hN
      (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z) = (z : B) := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_verschiebung p A k ρ hρ N hN z

theorem consume_wittCharPRestrictedDividedFrobenius_VElement (w : B) :
    wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN
      (wittCharPRestrictedVElement p A k ρ hρ N hN w) = w := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_VElement p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedDividedFrobenius_relation (z : I) :
    wittCharPRestrictedFrobenius p A k ρ hρ N hN (z : B) =
      (p : B) * wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ N hN z

theorem consume_wittCharPRestrictedDividedFrobenius_VOne :
    wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN
      (wittCharPRestrictedVElement p A k ρ hρ N hN 1) = 1 := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_VOne p A k ρ hρ N hN

theorem consume_wittCharPRestrictedDividedFrobenius_span_range :
    Submodule.span B (Set.range (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN)) = ⊤ := by
  exact VasiuICM.wittCharPRestrictedDividedFrobenius_span_range p A k ρ hρ N hN

end CharPDividedOriginalConsumer
