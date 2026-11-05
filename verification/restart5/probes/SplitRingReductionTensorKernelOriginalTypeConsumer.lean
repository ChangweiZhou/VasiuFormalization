import RequestProject.Reuse.SplitRingReductionTensorKernel
import Mathlib.LinearAlgebra.TensorProduct.Associator
import RequestProject.Reuse.SplitRingReductionLinear
noncomputable section
open TensorProduct
namespace SplitRingReductionTensorKernelOriginalConsumer
open VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]

def consume_splitRingReductionTensorKernelInclusion :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    (RingHom.ker ε) ⊗[R] P →ₗ[R] S ⊗[R] P := by
  exact VasiuICM.splitRingReductionTensorKernelInclusion R S i ε h P

theorem consume_splitRingReductionTensorKernelInclusion_injective :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    Function.Injective (splitRingReductionTensorKernelInclusion R S i ε h P) := by
  exact VasiuICM.splitRingReductionTensorKernelInclusion_injective R S i ε h P

theorem consume_splitRingReductionTensorKernelInclusion_range :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    LinearMap.range (splitRingReductionTensorKernelInclusion R S i ε h P) =
      LinearMap.ker ((splitRingReductionLinear R S i ε h).rTensor P) := by
  exact VasiuICM.splitRingReductionTensorKernelInclusion_range R S i ε h P

theorem consume_splitRingReductionTensorKernelInclusion_tmul
    (j : RingHom.ker ε) (x : P) :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    splitRingReductionTensorKernelInclusion R S i ε h P (j ⊗ₜ[R] x) =
      (j : S) ⊗ₜ[R] x := by
  exact VasiuICM.splitRingReductionTensorKernelInclusion_tmul R S i ε h P j x

def consume_splitRingReductionTensorToModule :
    letI := Module.compHom S i;
    S ⊗[R] P →ₗ[R] P := by
  exact VasiuICM.splitRingReductionTensorToModule R S i ε h P

theorem consume_splitRingReductionTensorToModule_tmul (s : S) (x : P) :
    letI := Module.compHom S i;
    splitRingReductionTensorToModule R S i ε h P (s ⊗ₜ[R] x) = ε s • x := by
  exact VasiuICM.splitRingReductionTensorToModule_tmul R S i ε h P s x

theorem consume_splitRingReductionTensorToModule_ker :
    letI := Module.compHom S i;
    LinearMap.ker (splitRingReductionTensorToModule R S i ε h P) =
      LinearMap.ker ((splitRingReductionLinear R S i ε h).rTensor P) := by
  exact VasiuICM.splitRingReductionTensorToModule_ker R S i ε h P

theorem consume_splitRingReductionTensorKernelInclusion_range_toModule :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    LinearMap.range (splitRingReductionTensorKernelInclusion R S i ε h P) =
      LinearMap.ker (splitRingReductionTensorToModule R S i ε h P) := by
  exact VasiuICM.splitRingReductionTensorKernelInclusion_range_toModule R S i ε h P

end SplitRingReductionTensorKernelOriginalConsumer
