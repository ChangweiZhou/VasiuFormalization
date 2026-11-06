import RequestProject.Reuse.WittCharPFrobeniusNilThetaFrobeniusCoefficient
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

local instance thetaFrobeniusCoefficientConsumerOriginalCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaFrobeniusCoefficientConsumerTwistedCharP : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p


def consume_wittCharPFrobeniusNilThetaLinearEquiv_frobeniusHom :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) ((wittUnitizationRestrictedCoefficientMap p A X (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.frobeniusHom A p X)) z) = wittRestrictedIdealCharPFrobenius p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) z := wittCharPFrobeniusNilThetaLinearEquiv_frobeniusHom p A k ρ hρ n hn X d hd
end VasiuICM
