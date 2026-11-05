import RequestProject.Reuse.WittKernelDividedFrobenius
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
def wittFullKernelVElement (w : (WittVector p A)) : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  exact ⟨WittVector.verschiebung w, WittVector.verschiebung_coeff_zero w⟩

theorem wittFullKernelVElement_coe (w : (WittVector p A)) : (wittFullKernelVElement p A w : (WittVector p A)) = WittVector.verschiebung w := by
  rfl

theorem wittFullKernelDivided_VElement (w : (WittVector p A)) : wittKernelDividedFrobenius p A (wittFullKernelVElement p A w) = w := by
  apply WittVector.verschiebung_injective
  exact wittKernelDividedFrobenius_verschiebung p A (wittFullKernelVElement p A w)

theorem wittFullKernelDivided_relation (z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A))) : (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) = (p : (WittVector p A)) * wittKernelDividedFrobenius p A z := by
  calc
    (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) = (WittVector.frobenius (p := p) (R := A)) (WittVector.verschiebung (wittKernelDividedFrobenius p A z)) :=
      congrArg (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius_verschiebung p A z).symm
    _ = wittKernelDividedFrobenius p A z * (p : (WittVector p A)) := WittVector.frobenius_verschiebung _
    _ = (p : (WittVector p A)) * wittKernelDividedFrobenius p A z := mul_comm _ _

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittFullKernelVElement
#print axioms VasiuICM.wittFullKernelVElement
#check @VasiuICM.wittFullKernelVElement_coe
#print axioms VasiuICM.wittFullKernelVElement_coe
#check @VasiuICM.wittFullKernelDivided_VElement
#print axioms VasiuICM.wittFullKernelDivided_VElement
#check @VasiuICM.wittFullKernelDivided_relation
#print axioms VasiuICM.wittFullKernelDivided_relation
