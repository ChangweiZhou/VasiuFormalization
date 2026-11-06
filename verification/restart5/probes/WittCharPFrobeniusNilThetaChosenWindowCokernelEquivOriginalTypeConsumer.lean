import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenWindowCokernelEquiv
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
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
local instance thetaChosenWindowEquivConsumerCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaChosenWindowEquivConsumerCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
def consume_wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv :
  (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv p A k ρ hρ n hn T X
def consume_chosenWindowEquiv_literalDefinition :
  (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn T T.nilpotent X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
example : wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T X = consume_chosenWindowEquiv_literalDefinition.{uA,uK,uT,uP} p A k ρ hρ n hn T X := rfl
example :
  (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  let e := wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T X
  exact { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply, map_add' := e.map_add }
end VasiuICM
