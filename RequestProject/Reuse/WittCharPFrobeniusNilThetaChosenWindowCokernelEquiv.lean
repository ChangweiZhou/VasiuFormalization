import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenCokernelEquiv
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelEquiv
import RequestProject.Reuse.FrobeniusNilTestFunctor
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
local instance thetaChosenWindowEquivCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
local instance thetaChosenWindowEquivCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p T)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p T) p
def wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv :
  (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (Classical.choose (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) (Classical.choose_spec (VasiuFrobeniusNilTest.augmentation_nilpotent A p T T.nilpotent)) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T (Classical.choose T.nilpotent) (Classical.choose_spec T.nilpotent) ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn T T.nilpotent X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv
#print axioms VasiuICM.wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv
