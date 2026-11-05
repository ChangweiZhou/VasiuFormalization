import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
open TensorProduct
namespace VasiuICM
variable {R S A : Type*} [CommRing R]
  [AddCommGroup S] [Module R S] [AddCommGroup A] [Module R A]
variable (ε : S →ₗ[R] A) (i : A →ₗ[R] S) (hi : ε.comp i = LinearMap.id)

/-- Retraction onto the kernel of a split linear reduction. -/
def splitReductionKernelProjection : S →ₗ[R] LinearMap.ker ε :=
  (LinearMap.id - i.comp ε).codRestrict (LinearMap.ker ε) (by
    intro x
    change ε (x - i (ε x)) = 0
    have h : ε (i (ε x)) = ε x := LinearMap.congr_fun hi (ε x)
    simp only [map_sub, h, sub_self])

@[simp] theorem splitReductionKernelProjection_apply (x : S) :
    (splitReductionKernelProjection ε i hi x : S) = x - i (ε x) := rfl

 theorem splitReductionKernelProjection_subtype :
    (splitReductionKernelProjection ε i hi).comp (LinearMap.ker ε).subtype =
      LinearMap.id := by
  ext x
  change (x : S) - i (ε x) = x
  simp

 theorem splitReductionKernelProjection_complement :
    (LinearMap.ker ε).subtype.comp (splitReductionKernelProjection ε i hi) =
      LinearMap.id - i.comp ε := rfl

variable (P : Type*) [AddCommGroup P] [Module R P]

include i hi
/-- Tensoring the split kernel inclusion stays injective, with no flatness hypothesis. -/
theorem splitReductionTensorKernel_injective :
    Function.Injective ((LinearMap.ker ε).subtype.rTensor P) := by
  have h : ((splitReductionKernelProjection ε i hi).rTensor P).comp
      ((LinearMap.ker ε).subtype.rTensor P) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, splitReductionKernelProjection_subtype,
      LinearMap.rTensor_id]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun h x)

/-- The literal tensor inclusion has exactly the kernel of the tensor reduction as range. -/
theorem splitReductionTensorKernel_range :
    LinearMap.range ((LinearMap.ker ε).subtype.rTensor P) =
      LinearMap.ker (ε.rTensor P) := by
  have hz : ε.comp (LinearMap.ker ε).subtype = 0 := by
    ext x
    exact x.property
  have hc : ((LinearMap.ker ε).subtype.rTensor P).comp
      ((splitReductionKernelProjection ε i hi).rTensor P) =
      LinearMap.id - (i.rTensor P).comp (ε.rTensor P) := by
    rw [← LinearMap.rTensor_comp, splitReductionKernelProjection_complement,
      LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.rTensor_comp]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change (ε.rTensor P) (((LinearMap.ker ε).subtype.rTensor P) x) = 0
    rw [← LinearMap.rTensor_comp_apply, hz, LinearMap.rTensor_zero]
    rfl
  · intro hz
    refine ⟨(splitReductionKernelProjection ε i hi).rTensor P z, ?_⟩
    have h := LinearMap.congr_fun hc z
    change ε.rTensor P z = 0 at hz
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hz, map_zero, sub_zero] using h

omit i hi
/-- Pure tensors are mapped by the actual kernel subtype, not an abstract realization. -/
@[simp] theorem splitReductionTensorKernel_tmul (j : LinearMap.ker ε) (x : P) :
    ((LinearMap.ker ε).subtype.rTensor P) (j ⊗ₜ[R] x) = (j : S) ⊗ₜ[R] x := by
  rfl
end VasiuICM
