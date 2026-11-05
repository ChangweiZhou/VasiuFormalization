import Mathlib.Algebra.Module.TransferInstance
noncomputable section
namespace VasiuICM
universe uA uG uH
variable (A : Type uA) [Semiring A] (G : Type uG) [AddCommGroup G]
  (H : Type uH) [AddCommGroup H] [Module A H] (e : G ≃+ H)
def addEquivTransportLinear : letI := e.module A; G ≃ₗ[A] H := by
  letI := e.module A
  refine { e with map_smul' := ?_ }
  intro a z
  change e (e.symm (a • e z)) = a • e z
  exact e.apply_symm_apply _

theorem addEquivTransportLinear_apply : letI := e.module A; ∀ z : G, addEquivTransportLinear A G H e z = e z := by
  letI := e.module A
  intro z
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.addEquivTransportLinear
#print axioms VasiuICM.addEquivTransportLinear
#check @VasiuICM.addEquivTransportLinear_apply
#print axioms VasiuICM.addEquivTransportLinear_apply
