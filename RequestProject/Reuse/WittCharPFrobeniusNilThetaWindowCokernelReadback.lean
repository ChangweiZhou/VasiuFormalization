import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelEquiv
import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMk
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (T : Type uT) [NonUnitalCommRing T] [Module A T]
  [IsScalarTower A T T] [SMulCommClass A T T]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))^d = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
theorem wittCharPFrobeniusNilThetaWindowCokernelEquiv_mk :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p T))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let tE : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X ≃+ (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] FX := wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn T d hd X
  ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X, (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X) ((wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) z) = (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd FX) (tE z) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p T))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let tE : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X ≃+ (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] FX := wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn T d hd X
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  intro _ _ z
  exact wittCharPFrobeniusNilThetaCokernelEquiv_mk p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowCokernelEquiv_mk
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowCokernelEquiv_mk
