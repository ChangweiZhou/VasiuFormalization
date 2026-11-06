import RequestProject.Reuse.WittCharPUnitizationWindowCokernel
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
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
def consume_object : Type (max uA uT uP) := (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X)
example : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) = (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)) := rfl
def consume_instance : AddCommGroup (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd X) := wittCharPUnitizationWindowCokernelAddCommGroup p A k ρ hρ n hn T d hd X
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  wittCharPUnitizationWindowCokernelAddCommGroup p A k ρ hρ n hn T d hd X = (inferInstance : AddCommGroup (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  rfl
end VasiuICM
