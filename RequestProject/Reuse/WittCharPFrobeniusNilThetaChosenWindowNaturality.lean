import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenWindowCokernelEquiv
import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenCokernelEquiv
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelNaturality
import RequestProject.Reuse.WittCharPUnitizationWindowBoundEquivNaturality
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.FrobeniusNilTestFunctor

-- Mathlib v4.31: elaboration here is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search for these tensor products is slower.
set_option synthInstance.maxHeartbeats 400000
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
local instance thetaChosenWindowCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaChosenWindowCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
theorem wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural :
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map f
  let EX : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv p A k ρ hρ n hn T X)
  let EY : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv p A k ρ hρ n hn T Y)
  let sourceMap : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X Y f)
  let targetMap : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX FY ff)
  EY.toAddMonoidHom.comp sourceMap = targetMap.comp EX.toAddMonoidHom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  let FX := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X
  let FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj Y
  let ff : FX ⟶ FY := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map f
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FX (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FX.hodge FX.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) FY (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) FY.hodge FY.ideal_hodge
  let EX : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv p A k ρ hρ n hn T X)
  let EY : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv p A k ρ hρ n hn T Y)
  let sourceMap : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X Y f)
  let targetMap : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FY) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) FX FY ff)
  intro _ _ _ _ _ _ _
  apply AddMonoidHom.ext
  intro z
  have hb := wittCharPUnitizationCokernelBoundEquiv_window_natural p A k ρ hρ n hn
    (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X Y f ((Classical.choose T.nilpotent)+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent)) z
  have hbnd := wittCharPFrobeniusNilThetaCokernelEquiv_window_natural p A k ρ hρ n hn
    T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) X Y f
  have hbnd_apply := DFunLike.congr_fun hbnd ((wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span ((Classical.choose T.nilpotent)+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent)) X.quotient_projective) z)
  exact (congrArg (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) Y) hb).trans hbnd_apply
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural
#print axioms VasiuICM.wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural
