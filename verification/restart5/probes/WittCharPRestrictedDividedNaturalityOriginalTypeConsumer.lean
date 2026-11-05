import RequestProject.Reuse.WittCharPRestrictedDividedNaturality

/-! Native zero-head ideal maps and divided-Frobenius compatibility for characteristic-p test rings. -/
noncomputable section
universe uA uB uK uL
namespace DividedNaturalityOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
variable (ρA : A →+* k) (hA : Function.Surjective ρA)
variable (ρB : B →+* l) (hB : Function.Surjective ρB)
variable (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
variable (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
local notation "WA" => wittCharPRestrictedSubring p A k ρA hA N hN
local notation "WB" => wittCharPRestrictedSubring p B l ρB hB M hM
local notation "IA" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)
local notation "IB" => RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)
local notation "g" => wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft

theorem consume_wittCharPRestrictedMap_constantCoeff (w : WA) :
    wittCharPRestrictedConstantCoeff p B l ρB hB M hM (g w) =
      f (wittCharPRestrictedConstantCoeff p A k ρA hA N hN w) := by
  exact VasiuICM.wittCharPRestrictedMap_constantCoeff p A k B l ρA hA ρB hB N M hN hM f t hft w

def consume_wittCharPRestrictedIdealMap : IA →ₛₗ[g] IB := by
  exact VasiuICM.wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft

theorem consume_wittCharPRestrictedIdealMap_coe (z : IA) :
    (wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft z : WB) =
      g (z : WA) := by
  exact VasiuICM.wittCharPRestrictedIdealMap_coe p A k B l ρA hA ρB hB N M hN hM f t hft z

theorem consume_wittCharPRestrictedMap_divided (z : IA) :
    g (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN z) =
      wittCharPRestrictedDividedFrobenius p B l ρB hB M hM
        (wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft z) := by
  exact VasiuICM.wittCharPRestrictedMap_divided p A k B l ρA hA ρB hB N M hN hM f t hft z

theorem consume_wittCharPRestrictedIdealMap_VElement (w : WA) :
    wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedVElement p A k ρA hA N hN w) =
      wittCharPRestrictedVElement p B l ρB hB M hM (g w) := by
  exact VasiuICM.wittCharPRestrictedIdealMap_VElement p A k B l ρA hA ρB hB N M hN hM f t hft w

end DividedNaturalityOriginalConsumer
