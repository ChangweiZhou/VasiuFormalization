import RequestProject.Reuse.WittFullKernelFrame
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
def consume_wittFullKernelVElement (w : (WittVector p A)) : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := wittFullKernelVElement p A w

theorem consume_wittFullKernelVElement_coe (w : (WittVector p A)) : (wittFullKernelVElement p A w : (WittVector p A)) = WittVector.verschiebung w := wittFullKernelVElement_coe p A w

theorem consume_wittFullKernelDivided_VElement (w : (WittVector p A)) : wittKernelDividedFrobenius p A (wittFullKernelVElement p A w) = w := wittFullKernelDivided_VElement p A w

theorem consume_wittFullKernelDivided_relation (z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A))) : (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) = (p : (WittVector p A)) * wittKernelDividedFrobenius p A z := wittFullKernelDivided_relation p A z

end VasiuICM
