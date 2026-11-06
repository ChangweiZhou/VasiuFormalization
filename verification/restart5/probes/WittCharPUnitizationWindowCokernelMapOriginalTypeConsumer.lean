import RequestProject.Reuse.WittCharPUnitizationWindowCokernelMap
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
def consume_cache : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f)
def reconstruct_literal_body : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd Y) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
  exact (wittCharPUnitizationRelativeWindowCokernelMap p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective)
example : (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f) = reconstruct_literal_body p A k ρ hρ n hn T d hd X Y f := rfl
example : let e : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd Y) := (wittCharPUnitizationWindowCokernelMap p A k ρ hρ n hn T d hd X Y f); e = ({
    toFun := e.toFun
    map_zero' := e.map_zero
    map_add' := e.map_add } : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) →+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd Y)) := by
  intro e
  rfl
end VasiuICM
