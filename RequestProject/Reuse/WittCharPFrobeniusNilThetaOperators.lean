import RequestProject.Reuse.WittCharPFrobeniusNilThetaZeroHead
import RequestProject.Reuse.WittFullKernelMap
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

local instance thetaOperatorsOriginalCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaOperatorsTwistedCharP : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p

theorem wittCharPFrobeniusNilThetaLinearEquiv_frobenius :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), (WittVector.map (p := p) (VasiuFrobeniusNilTest.theta A p X)) (WittVector.frobenius (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)))) = WittVector.frobenius ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  exact wittFullKernelMap_frobenius p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (Unitization A X) (VasiuFrobeniusNilTest.theta A p X) (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)))

theorem wittCharPFrobeniusNilThetaLinearEquiv_divided :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ (z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))))) (h0 : (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0), (WittVector.map (p := p) (VasiuFrobeniusNilTest.theta A p X)) (wittKernelDividedFrobenius p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) ⟨(z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))), h0⟩) = wittKernelDividedFrobenius p (Unitization A X) ⟨((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)), (wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd z).2 h0⟩ := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z h0
  exact wittFullKernelMap_divided p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (Unitization A X) (VasiuFrobeniusNilTest.theta A p X) ⟨(z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))), h0⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_frobenius
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_frobenius
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_divided
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_divided
