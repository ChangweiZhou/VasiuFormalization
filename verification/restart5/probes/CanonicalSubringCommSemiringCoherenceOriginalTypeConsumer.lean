import RequestProject.Reuse.CanonicalSubringCommSemiringCoherence

namespace VasiuICM
example
    (R : Type*) [inst : CommRing R] (s : Subring R) :
    @CommRing.toCommSemiring s (Subring.toCommRing s) =
      @SubsemiringClass.toCommSemiring (Subring R) s R
        (@CommRing.toCommSemiring R inst) inferInstance inferInstance :=
  canonicalSubring_commSemiring_coherence R s
end VasiuICM
