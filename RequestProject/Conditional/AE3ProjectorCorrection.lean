import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import RequestProject.Verified.NilpotentConjugationLinearization

/-!
# Projector image/kernel splitting and the exact next-layer boundary

The idempotent projector gives a valid linear-algebra decomposition of an
infinitesimal correction.  Replacing that correction by its projected part
modulo the next nilpotent layer additionally requires the source-facing
kernel-triviality statement isolated below.  No group-valued lifting or full
nilpotent induction is claimed.
-/

namespace VasiuICM

universe uR uM

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Actual projector data in corrected AE.3's second step.** -/
structure AE3ProjectorCorrectionData where
  Lie : Submodule R (Module.End R M)
  projector : Module.End R (Module.End R M)
  projector_idempotent : projector.comp projector = projector
  projector_range : LinearMap.range projector = Lie
  kernelComplement : Submodule R (Module.End R M)
  kernel_eq : LinearMap.ker projector = kernelComplement
  TorusLie₁ : Submodule R (Module.End R M)
  TorusLie₂ : Submodule R (Module.End R M)

namespace AE3ProjectorCorrectionData

/-- **Idempotent-projector image/kernel splitting in corrected AE.3.**  The
projected element belongs to the image Lie summand, while the discarded
component belongs to the specified kernel complement.  This is linear algebra,
not yet Vasiu's modulo-next-layer correction. -/
theorem projector_image_kernel_split
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (A : Module.End R M) :
    D.projector A ∈ D.Lie ∧ A - D.projector A ∈ D.kernelComplement := by
  constructor
  · rw [← D.projector_range]
    exact ⟨A, rfl⟩
  · rw [← D.kernel_eq, LinearMap.mem_ker]
    have happ : D.projector (D.projector A) = D.projector A := by
      have h := LinearMap.congr_fun D.projector_idempotent A
      simpa using! h
    simp [map_sub, happ]

/-- **Exact source-facing kernel-triviality boundary in corrected AE.3.**
For the actual element `A`, the discarded projector-kernel component has
commutator with every element of the actual first torus Lie submodule in the
specified next layer. -/
structure ProjectorKernelTrivialModNextLayerInterface
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (A : Module.End R M) where
  nextLayer : Submodule R (Module.End R M)
  nextLayerCongruent : ∀ x ∈ D.TorusLie₁,
    (A - D.projector A) * x - x * (A - D.projector A) ∈ nextLayer

/-- **Replacement of `A` by `ΠA` in the linearized conjugation formula modulo
the next layer.**  The difference between `x+[A,x]` and `x+[ΠA,x]` belongs to
the actual next layer, by the exact kernel-triviality source input. -/
theorem linearized_conjugation_replace_by_projector
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (A : Module.End R M)
    (I : ProjectorKernelTrivialModNextLayerInterface D A)
    (x : Module.End R M) (hx : x ∈ D.TorusLie₁) :
    (x + (A * x - x * A)) -
      (x + (D.projector A * x - x * D.projector A)) ∈ I.nextLayer := by
  have h := I.nextLayerCongruent x hx
  convert h using 1 <;> noncomm_ring

end AE3ProjectorCorrectionData
end VasiuICM

#print axioms VasiuICM.AE3ProjectorCorrectionData.projector_image_kernel_split
#print axioms VasiuICM.AE3ProjectorCorrectionData.linearized_conjugation_replace_by_projector
