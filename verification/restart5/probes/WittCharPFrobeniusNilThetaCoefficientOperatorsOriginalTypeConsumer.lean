import RequestProject.Reuse.WittCharPFrobeniusNilThetaCoefficientOperators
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

local instance thetaCoefficientOperatorsConsumerOriginalCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaCoefficientOperatorsConsumerTwistedCharP : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p

def consume_wittCharPFrobeniusNilThetaLinearEquiv_frobenius_relative :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) (wittRestrictedIdealCharPFrobenius p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))) z) = wittRestrictedIdealCharPFrobenius p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z) := wittCharPFrobeniusNilThetaLinearEquiv_frobenius_relative p A k ρ hρ n hn X d hd

def consume_wittCharPFrobeniusNilThetaLinearEquiv_divided_relative :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ (z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))))) (h0 : (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) (wittRestrictedIdealZeroHeadDivided p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))) z h0) = wittRestrictedIdealZeroHeadDivided p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z) ((wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd z).2 h0) := wittCharPFrobeniusNilThetaLinearEquiv_divided_relative p A k ρ hρ n hn X d hd

end VasiuICM
