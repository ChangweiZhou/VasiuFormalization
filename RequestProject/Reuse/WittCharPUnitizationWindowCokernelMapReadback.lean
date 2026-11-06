import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMap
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
  (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f : X ⟶ Y)
theorem wittCharPUnitizationWindowCokernelMap_mk :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  ∀ z : (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X, (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f) ((wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd X) z) = (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd Y) ((f.toLinearMap.lTensor (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T)))) z) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  intro z
  exact wittCharPUnitizationRelativeWindowCokernelMap_mk p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationWindowCokernelMap_mk
#print axioms VasiuICM.wittCharPUnitizationWindowCokernelMap_mk
