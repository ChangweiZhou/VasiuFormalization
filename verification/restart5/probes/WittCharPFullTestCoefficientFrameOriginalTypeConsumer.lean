import RequestProject.Reuse.WittCharPFullTestCoefficientFrame
set_option pp.universes true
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
def consume_wittCharPFullTestCoefficientMap  : (wittCharPRestrictedSubring p A k ρA hA N hN) →+* (WittVector p B) := wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft

def consume_wittCharPFullTestCoefficientKernelMap (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) : (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) := wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft z

theorem consume_wittCharPFullTestCoefficientMap_frobenius (a : (wittCharPRestrictedSubring p A k ρA hA N hN)) : wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft ((wittCharPRestrictedFrobenius p A k ρA hA N hN) a) = WittVector.frobenius (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft a) := wittCharPFullTestCoefficientMap_frobenius p A k B κ ρA hA ρB hB N M hN hM f t hft a

theorem consume_wittCharPFullTestCoefficientMap_divided (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) : wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft ((wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) z) = wittKernelDividedFrobenius p B (wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft z) := wittCharPFullTestCoefficientMap_divided p A k B κ ρA hA ρB hB N M hN hM f t hft z

end VasiuICM
