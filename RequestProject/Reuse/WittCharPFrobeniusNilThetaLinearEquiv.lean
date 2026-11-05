import RequestProject.Reuse.WittCharPFrobeniusNilThetaScalar
import RequestProject.Reuse.FrobeniusNilTestCoefficientAddEquiv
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
def wittCharPFrobeniusNilThetaLinearEquiv :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ≃ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  exact LinearEquiv.ofBijective (wittCharPFrobeniusNilThetaLinearMap p A k ρ hρ n hn X) (VasiuFrobeniusNilTest.coefficientAddEquiv A p X d hd).bijective

theorem wittCharPFrobeniusNilThetaLinearEquiv_toLinearMap :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).toLinearMap = (wittCharPFrobeniusNilThetaLinearMap p A k ρ hρ n hn X) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  rfl

theorem wittCharPFrobeniusNilThetaLinearEquiv_toAddEquiv :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).toAddEquiv = (VasiuFrobeniusNilTest.coefficientAddEquiv A p X d hd) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  apply AddEquiv.ext
  intro z
  rfl

theorem wittCharPFrobeniusNilThetaLinearEquiv_coe :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)) = WittVector.map (VasiuFrobeniusNilTest.theta A p X) z := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  rfl

theorem wittCharPFrobeniusNilThetaLinearEquiv_symm_coe :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), WittVector.map (VasiuFrobeniusNilTest.theta A p X) ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) = (z : WittVector p (Unitization A X)) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  have hh := congrArg (fun w : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) => (w : WittVector p (Unitization A X))) ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).apply_symm_apply z)
  exact hh

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_toLinearMap
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_toLinearMap
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_toAddEquiv
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_toAddEquiv
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_coe
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_coe
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_coe
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_coe
