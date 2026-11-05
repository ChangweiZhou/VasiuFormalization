import RequestProject.Reuse.SplitRingRelativeProjection
noncomputable section
open TensorProduct
namespace SplitRingRelativeProjectionOriginalConsumer
open VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)

def consume_splitRingRelativeProjection :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    S →ₗ[R] RingHom.ker ε := by
  exact VasiuICM.splitRingRelativeProjection R S i ε h

theorem consume_splitRingRelativeProjection_coe (s : S) :
    (splitRingRelativeProjection R S i ε h s : S) = s - i (ε s) := by
  exact VasiuICM.splitRingRelativeProjection_coe R S i ε h s

theorem consume_splitRingRelativeProjection_kernel (a : RingHom.ker ε) :
    splitRingRelativeProjection R S i ε h (a : S) = a := by
  exact VasiuICM.splitRingRelativeProjection_kernel R S i ε h a

theorem consume_splitRingRelativeProjection_mem (I : Ideal S)
    (hI : ∀ a ∈ I, i (ε a) ∈ I) (a : S) (ha : a ∈ I) :
    (splitRingRelativeProjection R S i ε h a : S) ∈ I := by
  exact VasiuICM.splitRingRelativeProjection_mem R S i ε h I hI a ha

variable (P : Type*) [AddCommGroup P] [Module R P]

def consume_splitRingRelativeProjectionTensor :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    S ⊗[R] P →ₗ[R] (RingHom.ker ε) ⊗[R] P := by
  exact VasiuICM.splitRingRelativeProjectionTensor R S i ε h P

theorem consume_splitRingRelativeProjectionTensor_tmul (s : S) (x : P) :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    splitRingRelativeProjectionTensor R S i ε h P (s ⊗ₜ[R] x) =
      splitRingRelativeProjection R S i ε h s ⊗ₜ[R] x := by
  exact VasiuICM.splitRingRelativeProjectionTensor_tmul R S i ε h P s x

theorem consume_splitRingRelativeProjectionTensor_leftInverse :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    Function.LeftInverse (splitRingRelativeProjectionTensor R S i ε h P)
      (splitRingReductionTensorKernelInclusion R S i ε h P) := by
  exact VasiuICM.splitRingRelativeProjectionTensor_leftInverse R S i ε h P

theorem consume_splitRingRelativeProjectionTensor_complement :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    (splitRingReductionTensorKernelInclusion R S i ε h P).comp
      (splitRingRelativeProjectionTensor R S i ε h P) =
    LinearMap.id - ((splitRingSectionLinear R S i).rTensor P).comp
      ((splitRingReductionLinear R S i ε h).rTensor P) := by
  exact VasiuICM.splitRingRelativeProjectionTensor_complement R S i ε h P

end SplitRingRelativeProjectionOriginalConsumer
