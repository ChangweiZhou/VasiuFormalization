import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R D Q T : Type u} [CommRing R] [Field D] [Algebra R D]
  [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module D T]

/-- The literal rTensor of r↦r•c is injective if an actual field-linear
comparison sends d⊗c to d•ctarget with ctarget nonzero. Neither D nor Q is
assumed flat over R. Only the displayed pure-tensor formula is used. -/
theorem primitiveLine_rTensor_injective
    (c : Q) (ctarget : T) (E : D ⊗[R] Q ≃ₗ[D] T)
    (hE : ∀ d : D, E (d ⊗ₜ[R] c) = d • ctarget)
    (hc : ctarget ≠ 0) :
    Function.Injective ((LinearMap.toSpanSingleton R Q c).rTensor D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨d,rfl⟩ := (TensorProduct.lid R D).symm.surjective x
  have hzero : E (d ⊗ₜ[R] c) = 0 := by
    have h := congrArg (fun z : Q ⊗[R] D => E ((TensorProduct.comm R Q D) z)) hx
    simpa only [TensorProduct.lid_symm_apply,LinearMap.rTensor_tmul,
      LinearMap.toSpanSingleton_apply,one_smul,TensorProduct.comm_tmul,map_zero] using h
  have hd : d = 0 := (smul_eq_zero.mp ((hE d).symm.trans hzero)).resolve_right hc
  simp only [hd,map_zero]

end VasiuICM

#print axioms VasiuICM.primitiveLine_rTensor_injective
