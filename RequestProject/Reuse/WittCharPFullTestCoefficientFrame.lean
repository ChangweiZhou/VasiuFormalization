import RequestProject.Reuse.WittCharPFullCoefficientFrame
import RequestProject.Reuse.WittCharPRestrictedDividedNaturality
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (κ : Type uL) [Field κ] [CharP κ p] [PerfectRing κ p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* κ) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* κ) (hft : ρB.comp f = t.comp ρA)
def wittCharPFullTestCoefficientMap  : (wittCharPRestrictedSubring p A k ρA hA N hN) →+* (WittVector p B) := by
  exact (wittCharPRestrictedSubring p B κ ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft)

def wittCharPFullTestCoefficientKernelMap (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) : (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) := by
  exact wittCharPRestrictedKernelToFull p B κ ρB hB M hM ((wittCharPRestrictedIdealMap p A k B κ ρA hA ρB hB N M hN hM f t hft) z)

theorem wittCharPFullTestCoefficientMap_frobenius (a : (wittCharPRestrictedSubring p A k ρA hA N hN)) : wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft ((wittCharPRestrictedFrobenius p A k ρA hA N hN) a) = WittVector.frobenius (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft a) := by
  exact (congrArg (fun z : (wittCharPRestrictedSubring p B κ ρB hB M hM) => (z : (WittVector p B)))
    (wittCharPRestrictedMap_operators p A k B κ ρA hA ρB hB N M hN hM f t hft a).1).trans
    (wittCharPFullCoefficient_frobenius p B κ ρB hB M hM ((wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) a))

theorem wittCharPFullTestCoefficientMap_divided (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) : wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft ((wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) z) = wittKernelDividedFrobenius p B (wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft z) := by
  exact (congrArg (fun w : (wittCharPRestrictedSubring p B κ ρB hB M hM) => (w : (WittVector p B)))
    (wittCharPRestrictedMap_divided p A k B κ ρA hA ρB hB N M hN hM f t hft z)).trans
    (wittCharPFullCoefficient_divided p B κ ρB hB M hM ((wittCharPRestrictedIdealMap p A k B κ ρA hA ρB hB N M hN hM f t hft) z))

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullTestCoefficientMap
#print axioms VasiuICM.wittCharPFullTestCoefficientMap
#check @VasiuICM.wittCharPFullTestCoefficientKernelMap
#print axioms VasiuICM.wittCharPFullTestCoefficientKernelMap
#check @VasiuICM.wittCharPFullTestCoefficientMap_frobenius
#print axioms VasiuICM.wittCharPFullTestCoefficientMap_frobenius
#check @VasiuICM.wittCharPFullTestCoefficientMap_divided
#print axioms VasiuICM.wittCharPFullTestCoefficientMap_divided
