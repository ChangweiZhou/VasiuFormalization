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
def consume_mk :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) := wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd X
def reconstruct_mk_body :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
example :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd X) = reconstruct_mk_body p A k ρ hρ n hn T d hd X := rfl
example :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  let e : (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) := (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd X)
  e = ({ toFun := e.toFun, map_zero' := e.map_zero, map_add' := e.map_add } : (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X)) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  intro e
  rfl
end VasiuICM
