import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMap
import RequestProject.Reuse.WeakFrameWindowCategory
import RequestProject.Reuse.WittCharPUnitizationCokernelBoundEquiv
import RequestProject.Reuse.WittCharPUnitizationRelativeWindowCokernelNaturality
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
local instance windowBoundEquivCharT : CharP (Unitization A T) p := VasiuNilpotentSplitTest.characteristic A T p
variable (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A T))^e = ⊥)
theorem wittCharPUnitizationCokernelBoundEquiv_window_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  ∀ z : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X), (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn T d hd Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span e he Y.quotient_projective) ((wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f) z) = (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T e he X Y f) ((wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span e he X.quotient_projective) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  intro z
  exact wittCharPUnitizationRelativeWindowCokernelMap_natural p A k ρ hρ n hn T d hd
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span
    f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm
    T e he (NonUnitalAlgHom.id A T) X.quotient_projective Y.quotient_projective z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationCokernelBoundEquiv_window_natural
#print axioms VasiuICM.wittCharPUnitizationCokernelBoundEquiv_window_natural
