import RequestProject.Reuse.WittCharPFrobeniusNilThetaLinearEquiv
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
theorem wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)).coeff 0 = 0 ↔ (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  change VasiuFrobeniusNilTest.theta A p X ((z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0) = 0 ↔ _
  constructor
  · intro hz
    exact VasiuFrobeniusNilTest.theta_kernel_injective A p X
      ((z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0) 0 (z.property.1 0)
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))).zero_mem
      (hz.trans (map_zero (VasiuFrobeniusNilTest.theta A p X)).symm)
  · intro hz
    rw [hz, map_zero]

theorem wittCharPFrobeniusNilThetaLinearEquiv_mem_constantKernel_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z : WittVector p (Unitization A X)) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A X) →+* (Unitization A X)) ↔ (z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) →+* (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  exact wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd z

theorem wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff 0 = 0 ↔ (z : WittVector p (Unitization A X)).coeff 0 = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  have hh := wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z)
  rw [(wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).apply_symm_apply] at hh
  exact hh.symm

theorem wittCharPFrobeniusNilThetaLinearEquiv_symm_mem_constantKernel_iff :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd).symm z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) →+* (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))) ↔ (z : WittVector p (Unitization A X)) ∈ RingHom.ker (WittVector.constantCoeff : WittVector p (Unitization A X) →+* (Unitization A X)) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  exact wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff p A k ρ hρ n hn X d hd z

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_mem_constantKernel_iff
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_mem_constantKernel_iff
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_coeff_zero_iff
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_mem_constantKernel_iff
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_symm_mem_constantKernel_iff
