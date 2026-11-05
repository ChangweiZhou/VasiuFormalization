import RequestProject.Reuse.WittCharPRestrictedFrameData
noncomputable section
universe uA uK
namespace CharPFrameOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)
local notation "F" => wittCharPRestrictedFrobenius p A k ρ hρ N hN

def consume_wittCharPRestrictedFrameData : FrobeniusFrameData p B I F := by
  exact VasiuICM.wittCharPRestrictedFrameData p A k ρ hρ N hN

theorem consume_wittCharPRestrictedFrameData_divided :
    (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided =
      wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN := by
  exact VasiuICM.wittCharPRestrictedFrameData_divided p A k ρ hρ N hN

theorem consume_wittCharPRestrictedFrameData_theta (z : I) :
    F (z : B) = (p : B) * (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided z := by
  exact VasiuICM.wittCharPRestrictedFrameData_theta p A k ρ hρ N hN z

def consume_wittCharPRestrictedFrameQuotient : B ⧸ I ≃+* A := by
  exact VasiuICM.wittCharPRestrictedFrameQuotient p A k ρ hρ N hN

theorem consume_wittCharPRestrictedFrameQuotient_mk (w : B) :
    wittCharPRestrictedFrameQuotient p A k ρ hρ N hN (Ideal.Quotient.mk I w) =
      wittCharPRestrictedConstantCoeff p A k ρ hρ N hN w := by
  exact VasiuICM.wittCharPRestrictedFrameQuotient_mk p A k ρ hρ N hN w

theorem consume_wittCharPRestrictedFrameQuotient_symm (a : A) :
    (wittCharPRestrictedFrameQuotient p A k ρ hρ N hN).symm a =
      Ideal.Quotient.mk I (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) := by
  exact VasiuICM.wittCharPRestrictedFrameQuotient_symm p A k ρ hρ N hN a

theorem consume_wittCharPRestrictedFrameData_VOne :
    (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided
      (wittCharPRestrictedVElement p A k ρ hρ N hN 1) = 1 := by
  exact VasiuICM.wittCharPRestrictedFrameData_VOne p A k ρ hρ N hN

end CharPFrameOriginalConsumer
