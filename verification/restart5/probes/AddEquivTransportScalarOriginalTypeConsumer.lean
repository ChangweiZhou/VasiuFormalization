import RequestProject.Reuse.AddEquivTransportScalar
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uG uH
variable (A : Type uA) [Semiring A] (G : Type uG) [AddCommGroup G]
  (H : Type uH) [AddCommGroup H] [Module A H] (e : G ≃+ H)
theorem consume_addEquivTransportScalar_eq :
  letI := e.module A;
  ∀ (a : A) (z w : G), e w = a • e z → a • z = w := addEquivTransportScalar_eq A G H e
end VasiuICM
