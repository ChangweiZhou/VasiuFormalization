import RequestProject.Reuse.SplitReductionTensorKernel
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
open TensorProduct
namespace SplitReductionTensorKernelOriginalConsumer
open VasiuICM
variable {R S A : Type*} [CommRing R]
  [AddCommGroup S] [Module R S] [AddCommGroup A] [Module R A]
variable (ε : S →ₗ[R] A) (i : A →ₗ[R] S) (hi : ε.comp i = LinearMap.id)

def consume_splitReductionKernelProjection : S →ₗ[R] LinearMap.ker ε :=
  VasiuICM.splitReductionKernelProjection ε i hi

theorem consume_splitReductionKernelProjection_apply (x : S) :
    (splitReductionKernelProjection ε i hi x : S) = x - i (ε x) := by
  exact VasiuICM.splitReductionKernelProjection_apply ε i hi x

theorem consume_splitReductionKernelProjection_subtype :
    (splitReductionKernelProjection ε i hi).comp (LinearMap.ker ε).subtype =
      LinearMap.id := by
  exact VasiuICM.splitReductionKernelProjection_subtype ε i hi

theorem consume_splitReductionKernelProjection_complement :
    (LinearMap.ker ε).subtype.comp (splitReductionKernelProjection ε i hi) =
      LinearMap.id - i.comp ε := by
  exact VasiuICM.splitReductionKernelProjection_complement ε i hi

variable (P : Type*) [AddCommGroup P] [Module R P]
include i hi

theorem consume_splitReductionTensorKernel_injective :
    Function.Injective ((LinearMap.ker ε).subtype.rTensor P) := by
  exact VasiuICM.splitReductionTensorKernel_injective ε i hi P

theorem consume_splitReductionTensorKernel_range :
    LinearMap.range ((LinearMap.ker ε).subtype.rTensor P) =
      LinearMap.ker (ε.rTensor P) := by
  exact VasiuICM.splitReductionTensorKernel_range ε i hi P

omit i hi

theorem consume_splitReductionTensorKernel_tmul (j : LinearMap.ker ε) (x : P) :
    ((LinearMap.ker ε).subtype.rTensor P) (j ⊗ₜ[R] x) = (j : S) ⊗ₜ[R] x := by
  exact VasiuICM.splitReductionTensorKernel_tmul ε P j x
end SplitReductionTensorKernelOriginalConsumer
