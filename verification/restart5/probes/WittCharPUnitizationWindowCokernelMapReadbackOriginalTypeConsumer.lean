import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMapReadback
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
def consume_readback :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  ∀ z : (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X, (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f) ((wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd X) z) = (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd Y) ((f.toLinearMap.lTensor (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T)))) z) := wittCharPUnitizationWindowCokernelMap_mk p A k ρ hρ n hn T d hd X Y f
end VasiuICM
