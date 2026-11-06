import RequestProject.Reuse.WittCharPUnitizationWindowCokernel
import RequestProject.Reuse.WittCharPFrobeniusNilThetaCokernelEquiv
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowFunctor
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
def wittCharPFrobeniusNilThetaWindowCokernelEquiv : (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p T) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p T d hd) X) ≃+ (wittCharPUnitizationWindowCokernel p A k ρ hρ n hn T d hd ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact (wittCharPFrobeniusNilThetaCokernelEquiv p A k ρ hρ n hn T d hd X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowCokernelEquiv
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowCokernelEquiv
