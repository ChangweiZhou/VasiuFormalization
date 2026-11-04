import Mathlib.Algebra.Ring.Subring.Defs

namespace VasiuICM
universe uR

-- Explicit equality of existing canonical instance terms; not a new instance or simp attribute.
theorem canonicalSubring_commSemiring_coherence
    (R : Type uR) [inst : CommRing R] (s : Subring R) :
    @CommRing.toCommSemiring s (Subring.toCommRing s) =
      @SubsemiringClass.toCommSemiring (Subring R) s R
        (@CommRing.toCommSemiring R inst) inferInstance inferInstance := by
  rfl

end VasiuICM
