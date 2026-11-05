import RequestProject.Reuse.AddEquivTransportLinear
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uG uH
variable (A : Type uA) [Semiring A] (G : Type uG) [AddCommGroup G]
  (H : Type uH) [AddCommGroup H] [Module A H] (e : G ≃+ H)
def consume_addEquivTransportLinear : letI := e.module A; G ≃ₗ[A] H := addEquivTransportLinear A G H e

theorem consume_addEquivTransportLinear_apply : letI := e.module A; ∀ z : G, addEquivTransportLinear A G H e z = e z := addEquivTransportLinear_apply A G H e

end VasiuICM
