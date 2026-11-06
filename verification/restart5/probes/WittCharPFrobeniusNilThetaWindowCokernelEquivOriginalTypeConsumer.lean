import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowCokernelEquiv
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
def consume_cache : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X)
def reconstruct_literal_body : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact (wittCharPFrobeniusNilThetaCokernelEquiv p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
example : (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X) = reconstruct_literal_body p A k ρ hρ n hn T d hd X := rfl
example : let e : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := (wittCharPFrobeniusNilThetaWindowCokernelEquiv p A k ρ hρ n hn T d hd X); e = ({
    toFun := e.toFun
    invFun := e.invFun
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add } : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X))) := by
  intro e
  rfl
end VasiuICM
