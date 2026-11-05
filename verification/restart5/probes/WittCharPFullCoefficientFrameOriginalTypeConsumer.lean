import RequestProject.Reuse.WittCharPFullCoefficientFrame
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uk
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_wittCharPFullCoefficientInclusion : (wittCharPRestrictedSubring p A k ρ hρ n hn) →+* (WittVector p A) := wittCharPFullCoefficientInclusion p A k ρ hρ n hn

theorem consume_wittCharPFullCoefficientInclusion_apply (w : (wittCharPRestrictedSubring p A k ρ hρ n hn)) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) w = (w : (WittVector p A)) := wittCharPFullCoefficientInclusion_apply p A k ρ hρ n hn w

theorem consume_wittCharPFullCoefficient_constant : (WittVector.constantCoeff : (WittVector p A) →+* A).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) = (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) := wittCharPFullCoefficient_constant p A k ρ hρ n hn

theorem consume_wittCharPFullCoefficient_frobenius (w : (wittCharPRestrictedSubring p A k ρ hρ n hn)) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) w) = (WittVector.frobenius (p := p) (R := A)) ((wittCharPFullCoefficientInclusion p A k ρ hρ n hn) w) := wittCharPFullCoefficient_frobenius p A k ρ hρ n hn w

theorem consume_wittCharPFullCoefficient_kernel_le : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := wittCharPFullCoefficient_kernel_le p A k ρ hρ n hn

theorem consume_wittCharPFullCoefficient_divided (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z) = wittKernelDividedFrobenius p A ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) z) := wittCharPFullCoefficient_divided p A k ρ hρ n hn z

theorem consume_wittCharPFullCoefficient_VOne : (wittCharPRestrictedKernelToFull p A k ρ hρ n hn) (wittCharPRestrictedVElement p A k ρ hρ n hn 1) = wittFullKernelVElement p A 1 := wittCharPFullCoefficient_VOne p A k ρ hρ n hn

end VasiuICM
