import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelNaturality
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
local instance thetaWindowCokernelConsumerCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaWindowCokernelConsumerCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
def consume_wittCharPFrobeniusNilThetaCokernelEquiv_window_natural :
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map f
  let eX : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FX) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X)
  let eY : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) Y) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FY) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd Y)
  let mS : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X Y f)
  let mT : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FX) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FY) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd FX FY ff)
  eY.toAddMonoidHom.comp mS = mT.comp eX.toAddMonoidHom := by
  intro _ _ _ _ _ _ _
  have h := wittCharPFrobeniusNilThetaCokernelEquiv_window_natural p A k ρ hρ n hn T d hd X Y f
  exact h
end VasiuICM
