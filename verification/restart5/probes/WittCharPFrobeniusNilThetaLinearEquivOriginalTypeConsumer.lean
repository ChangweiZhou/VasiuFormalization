import RequestProject.Reuse.WittCharPFrobeniusNilThetaLinearEquiv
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
def consume_wittCharPFrobeniusNilThetaLinearEquiv :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ≃ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_toLinearMap :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).toLinearMap = (wittCharPFrobeniusNilThetaLinearMap p A k ρ hρ n hn X) := wittCharPFrobeniusNilThetaLinearEquiv_toLinearMap p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_toAddEquiv :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).toAddEquiv = (VasiuFrobeniusNilTest.coefficientAddEquiv A p X d hd) := wittCharPFrobeniusNilThetaLinearEquiv_toAddEquiv p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_coe :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)) = WittVector.map (VasiuFrobeniusNilTest.theta A p X) z := wittCharPFrobeniusNilThetaLinearEquiv_coe p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_symm_coe :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), WittVector.map (VasiuFrobeniusNilTest.theta A p X) ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) = (z : WittVector p (Unitization A X)) := wittCharPFrobeniusNilThetaLinearEquiv_symm_coe p A k ρ hρ n hn X d hd

end VasiuICM
