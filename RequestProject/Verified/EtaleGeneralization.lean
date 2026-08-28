import RequestProject.Verified.AffineEtaleLocus

/-!
# Generalization stability of pointwise étaleness

This is the affine topological form of the fact that the étale locus is open.
-/

namespace VasiuICM.Verified

/-- **Étaleness is stable under generalization of primes (standard openness of
the étale locus).**  If `q ≤ q'` and the map is étale at the specialization
`q'`, then it is étale at `q`. -/
theorem etaleAtPrime_of_le
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FinitePresentation A B]
    {q q' : Ideal B} [q.IsPrime] [q'.IsPrime]
    (hqq' : q ≤ q') (h : EtaleAtPrime A B q') :
    EtaleAtPrime A B q := by
  have hm : (⟨q', inferInstance⟩ : PrimeSpectrum B) ∈ Algebra.etaleLocus A B :=
    (mem_etaleLocus_iff_etaleAtPrime _).mpr h
  have hs :=
    (PrimeSpectrum.le_iff_specializes ⟨q, inferInstance⟩ ⟨q', inferInstance⟩).mp hqq'
  exact (mem_etaleLocus_iff_etaleAtPrime _).mp
    (hs.mem_open Algebra.isOpen_etaleLocus hm)

end VasiuICM.Verified
