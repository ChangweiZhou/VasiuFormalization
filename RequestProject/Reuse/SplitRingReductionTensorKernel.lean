import RequestProject.Reuse.SplitRingReductionLinear
import RequestProject.Reuse.SplitReductionTensorKernel
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section
open TensorProduct
namespace VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]

/-- Literal inclusion of the native ring kernel tensored over the split base. -/
def splitRingReductionTensorKernelInclusion :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    (RingHom.ker ε) ⊗[R] P →ₗ[R] S ⊗[R] P := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  exact ((LinearMap.ker (splitRingReductionLinear R S i ε h)).subtype.rTensor P).comp
    ((splitRingReductionKernelEquiv R S i ε h).toLinearMap.rTensor P)

/-- No flatness is needed because the reduction is split. -/
theorem splitRingReductionTensorKernelInclusion_injective :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    Function.Injective (splitRingReductionTensorKernelInclusion R S i ε h P) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  exact (splitReductionTensorKernel_injective (splitRingReductionLinear R S i ε h)
    (splitRingSectionLinear R S i) (splitRingReduction_section R S i ε h) P).comp
    ((splitRingReductionKernelEquiv R S i ε h).rTensor P).injective

/-- The native ring-kernel tensor has precisely the actual tensor reduction kernel as image. -/
theorem splitRingReductionTensorKernelInclusion_range :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    LinearMap.range (splitRingReductionTensorKernelInclusion R S i ε h P) =
      LinearMap.ker ((splitRingReductionLinear R S i ε h).rTensor P) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  have hr := splitReductionTensorKernel_range (splitRingReductionLinear R S i ε h)
    (splitRingSectionLinear R S i) (splitRingReduction_section R S i ε h) P
  rw [← hr]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨((splitRingReductionKernelEquiv R S i ε h).rTensor P) x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((splitRingReductionKernelEquiv R S i ε h).rTensor P).symm x, ?_⟩
    change ((LinearMap.ker (splitRingReductionLinear R S i ε h)).subtype.rTensor P)
      (((splitRingReductionKernelEquiv R S i ε h).rTensor P)
        (((splitRingReductionKernelEquiv R S i ε h).rTensor P).symm x)) = _
    rw [LinearEquiv.apply_symm_apply]

@[simp] theorem splitRingReductionTensorKernelInclusion_tmul
    (j : RingHom.ker ε) (x : P) :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    splitRingReductionTensorKernelInclusion R S i ε h P (j ⊗ₜ[R] x) =
      (j : S) ⊗ₜ[R] x := rfl

/-- The actual scalar reduction, with target the original base module. -/
def splitRingReductionTensorToModule :
    letI := Module.compHom S i;
    S ⊗[R] P →ₗ[R] P := by
  letI := Module.compHom S i
  exact (TensorProduct.lid R P).toLinearMap.comp
    ((splitRingReductionLinear R S i ε h).rTensor P)

@[simp] theorem splitRingReductionTensorToModule_tmul (s : S) (x : P) :
    letI := Module.compHom S i;
    splitRingReductionTensorToModule R S i ε h P (s ⊗ₜ[R] x) = ε s • x := rfl

/-- Passing through the tensor unit does not change the reduction kernel. -/
theorem splitRingReductionTensorToModule_ker :
    letI := Module.compHom S i;
    LinearMap.ker (splitRingReductionTensorToModule R S i ε h P) =
      LinearMap.ker ((splitRingReductionLinear R S i ε h).rTensor P) := by
  letI := Module.compHom S i
  ext z
  change (TensorProduct.lid R P)
    (((splitRingReductionLinear R S i ε h).rTensor P) z) = 0 ↔
    ((splitRingReductionLinear R S i ε h).rTensor P) z = 0
  exact (TensorProduct.lid R P).map_eq_zero_iff

theorem splitRingReductionTensorKernelInclusion_range_toModule :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    LinearMap.range (splitRingReductionTensorKernelInclusion R S i ε h P) =
      LinearMap.ker (splitRingReductionTensorToModule R S i ε h P) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  rw [splitRingReductionTensorToModule_ker]
  exact splitRingReductionTensorKernelInclusion_range R S i ε h P
end VasiuICM
