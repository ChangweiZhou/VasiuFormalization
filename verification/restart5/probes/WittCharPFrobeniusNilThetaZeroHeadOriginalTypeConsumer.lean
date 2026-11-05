import RequestProject.Reuse.WittCharPFrobeniusNilThetaZeroHead
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uX
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]

variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
def consume_wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)).coeff 0 = 0 ↔ (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0 := wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_mem_constantKernel_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A X) →+* (Unitization A X)) ↔ (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) →+* (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) := wittCharPFrobeniusNilThetaLinearEquiv_mem_constantKernel_iff p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0 ↔ (z : WittVector p (Unitization A X)).coeff 0 = 0 := wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_symm_mem_constantKernel_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) →+* (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ↔ (z : WittVector p (Unitization A X)) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A X) →+* (Unitization A X)) := wittCharPFrobeniusNilThetaLinearEquiv_symm_mem_constantKernel_iff p A k ρ hρ n hn X d hd

end VasiuICM
