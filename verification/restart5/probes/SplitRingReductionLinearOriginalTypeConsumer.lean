import RequestProject.Reuse.SplitRingReductionLinear
noncomputable section
namespace VasiuICM
universe uR uS
variable (R : Type uR) [CommRing R] (S : Type uS) [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)

def consumer_splitRingReductionLinear :
    letI := Module.compHom S i;
    S →ₗ[R] R := by
  exact splitRingReductionLinear R S i ε h

def consumer_splitRingSectionLinear :
    letI := Module.compHom S i;
    R →ₗ[R] S := by
  exact splitRingSectionLinear R S i

theorem consumer_splitRingReduction_section :
    letI := Module.compHom S i;
    (splitRingReductionLinear R S i ε h).comp (splitRingSectionLinear R S i) = LinearMap.id := by
  exact splitRingReduction_section R S i ε h

def consumer_splitRingReductionKernelEquiv :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    RingHom.ker ε ≃ₗ[R] LinearMap.ker (splitRingReductionLinear R S i ε h) := by
  exact splitRingReductionKernelEquiv R S i ε h

end VasiuICM
