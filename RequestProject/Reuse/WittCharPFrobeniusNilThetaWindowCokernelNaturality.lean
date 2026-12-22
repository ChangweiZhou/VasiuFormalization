import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMapReadback
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelReadback
import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMap
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelEquiv
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowTensorNaturality
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowFunctor
import RequestProject.Reuse.WittCharPUnitizationRelativeWindowCokernelMap

-- Mathlib v4.31: instance search for these iterated tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these iterated tensor products is slower.
set_option maxHeartbeats 1000000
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
local instance thetaWindowCokernelCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaWindowCokernelCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
theorem wittCharPFrobeniusNilThetaCokernelEquiv_window_natural :
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map f
  let eX : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FX) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X)
  let eY : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) Y) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FY) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd Y)
  let mS : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X Y f)
  let mT : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FX) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd FY) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd FX FY ff)
  eY.toAddMonoidHom.comp mS = mT.comp eX.toAddMonoidHom := by
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map f
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FX (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FX.hodge FX.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FY (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FY.hodge FY.ideal_hodge
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p T))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A T) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A T)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Y
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Y
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Y.hodge
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Y.hodge
  intro _ _ _ _ _ _ _
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    have hs := wittCharPUnitizationWindowCokernelMap_mk p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X Y f z
    have hy := wittCharPFrobeniusNilThetaWindowCokernelEquiv_mk p A k ρ hρ n hn T d hd Y ((f.toLinearMap.lTensor (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p T))))) z)
    have hx := wittCharPFrobeniusNilThetaWindowCokernelEquiv_mk p A k ρ hρ n hn T d hd X z
    have ht := wittCharPUnitizationWindowCokernelMap_mk p A k ρ hρ n hn T d hd FX FY ff ((wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn T d hd X) z)
    have hnat := congrArg (wittCharPUnitizationWindowCokernelMk p A k ρ hρ n hn T d hd FY) (wittCharPFrobeniusNilThetaTensorEquiv_window_natural p A k ρ hρ n hn T d hd X Y f.toLinearMap z)
    exact (congrArg (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd Y) hs).trans (hy.trans (hnat.trans (ht.symm.trans (congrArg (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd FX FY ff) hx).symm)))
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaCokernelEquiv_window_natural
#print axioms VasiuICM.wittCharPFrobeniusNilThetaCokernelEquiv_window_natural
