import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenWindowNaturality
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (T : AugmentationNilAlgebra.{uA,uT} A)
  (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f : X ⟶ Y)
local instance thetaChosenWindowConsumerCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaChosenWindowConsumerCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
def consume_wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural :
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).map f
  let EX : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T X)
  let EY : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) ≃+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T Y)
  let sourceMap : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) →+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) := (wittCharPUnitizationWindowCokernelMap.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X Y f)
  let targetMap : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) →+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPUnitizationWindowCokernelMap.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX FY ff)
  EY.toAddMonoidHom.comp sourceMap = targetMap.comp EX.toAddMonoidHom := wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural p A k ρ hρ n hn T X Y f
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map f).app ((VasiuFrobeniusNilTest.twistFunctor A p).obj T)).hom : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) →+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y)) = (wittCharPUnitizationWindowCokernelMap.{uA,uK,uT,uP} p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X Y f) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  rfl
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).map f
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FX (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FX.hodge FX.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FY (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FY.hodge FY.ideal_hodge
  ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map ff).app T).hom : (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) →+ (wittCharPUnitizationWindowCokernel.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY)) = (wittCharPUnitizationWindowCokernelMap.{uA,uK,uT,uP} p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX FY ff) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).map f
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FX (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FX.hodge FX.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FY (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FY.hodge FY.ideal_hodge
  intro _ _ _
  rfl
end VasiuICM
