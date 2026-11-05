import RequestProject.Reuse.SplitRingReductionTensorKernel

noncomputable section
open TensorProduct
namespace VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)

/-- Native ring-kernel projection derived from the split linear reduction. -/
def splitRingRelativeProjection :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    S →ₗ[R] RingHom.ker ε := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  exact (splitRingReductionKernelEquiv R S i ε h).symm.toLinearMap.comp
    (splitReductionKernelProjection (splitRingReductionLinear R S i ε h)
      (splitRingSectionLinear R S i) (splitRingReduction_section R S i ε h))

@[simp] theorem splitRingRelativeProjection_coe (s : S) :
    (splitRingRelativeProjection R S i ε h s : S) = s - i (ε s) := rfl

@[simp] theorem splitRingRelativeProjection_kernel (a : RingHom.ker ε) :
    splitRingRelativeProjection R S i ε h (a : S) = a := by
  apply Subtype.ext
  change (a : S) - i (ε a) = a
  have ha : ε a = 0 := a.property
  rw [ha, map_zero, sub_zero]

/-- Ideals stable under the section-reduction composite are stable under projection. -/
theorem splitRingRelativeProjection_mem (I : Ideal S)
    (hI : ∀ a ∈ I, i (ε a) ∈ I) (a : S) (ha : a ∈ I) :
    (splitRingRelativeProjection R S i ε h a : S) ∈ I :=
  I.sub_mem ha (hI a ha)

variable (P : Type*) [AddCommGroup P] [Module R P]

/-- Tensor projection onto the actual ring-kernel tensor. -/
def splitRingRelativeProjectionTensor :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    S ⊗[R] P →ₗ[R] (RingHom.ker ε) ⊗[R] P := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  exact (splitRingRelativeProjection R S i ε h).rTensor P

@[simp] theorem splitRingRelativeProjectionTensor_tmul (s : S) (x : P) :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    splitRingRelativeProjectionTensor R S i ε h P (s ⊗ₜ[R] x) =
      splitRingRelativeProjection R S i ε h s ⊗ₜ[R] x := rfl

/-- The tensor projection is a left inverse to the actual kernel inclusion. -/
theorem splitRingRelativeProjectionTensor_leftInverse :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    Function.LeftInverse (splitRingRelativeProjectionTensor R S i ε h P)
      (splitRingReductionTensorKernelInclusion R S i ε h P) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  have he : (splitRingRelativeProjectionTensor R S i ε h P).comp
      (splitRingReductionTensorKernelInclusion R S i ε h P) = LinearMap.id := by
    apply TensorProduct.ext
    ext a x
    change splitRingRelativeProjection R S i ε h (a : S) ⊗ₜ[R] x = a ⊗ₜ[R] x
    rw [splitRingRelativeProjection_kernel]
  exact fun z => LinearMap.congr_fun he z

/-- Exact complementary-projection formula with the split tensor reduction. -/
theorem splitRingRelativeProjectionTensor_complement :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    (splitRingReductionTensorKernelInclusion R S i ε h P).comp
      (splitRingRelativeProjectionTensor R S i ε h P) =
    LinearMap.id - ((splitRingSectionLinear R S i).rTensor P).comp
      ((splitRingReductionLinear R S i ε h).rTensor P) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  apply TensorProduct.ext
  ext s x
  change (s - i (ε s)) ⊗ₜ[R] x = s ⊗ₜ[R] x - i (ε s) ⊗ₜ[R] x
  exact TensorProduct.sub_tmul s (i (ε s)) x
end VasiuICM
