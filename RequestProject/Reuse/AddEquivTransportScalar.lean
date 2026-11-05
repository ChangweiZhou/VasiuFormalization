import Mathlib.Algebra.Module.TransferInstance
noncomputable section
namespace VasiuICM
universe uA uG uH
variable (A : Type uA) [Semiring A] (G : Type uG) [AddCommGroup G]
  (H : Type uH) [AddCommGroup H] [Module A H] (e : G ≃+ H)
theorem addEquivTransportScalar_eq :
  letI := e.module A;
  ∀ (a : A) (z w : G), e w = a • e z → a • z = w := by
  letI := e.module A
  intro a z w h
  apply e.injective
  exact (e.apply_symm_apply (a • e z)).trans h.symm
end VasiuICM
set_option pp.universes true
#check @VasiuICM.addEquivTransportScalar_eq
#print axioms VasiuICM.addEquivTransportScalar_eq
