import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace VasiuICM

/-- A pair generating the maximal ideal covers exactly the punctured spectrum. -/
theorem localPair_basicOpen_punctured
    {R : Type*} [CommRing R] [IsLocalRing R] (x y : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x, y} : Set R)) :
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) ∪
      (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum R)) =
      {q : PrimeSpectrum R | q ≠ IsLocalRing.closedPoint R} := by
  classical
  have hx : x ∈ IsLocalRing.maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (by simp)
  have hy : y ∈ IsLocalRing.maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (by simp)
  ext q
  simp only [Set.mem_union, PrimeSpectrum.mem_basicOpen, Set.mem_setOf_eq]
  constructor
  · intro h heq
    subst q
    exact h.elim (fun h => h hx) (fun h => h hy)
  · intro h
    by_cases hqx : x ∈ q.asIdeal
    · by_cases hqy : y ∈ q.asIdeal
      · exfalso
        apply h
        apply PrimeSpectrum.ext
        apply le_antisymm
        · exact IsLocalRing.le_maximalIdeal q.isPrime.ne_top
        · change IsLocalRing.maximalIdeal R ≤ q.asIdeal
          rw [hm]
          apply Ideal.span_le.mpr
          intro z hz
          rcases hz with rfl | hz
          · exact hqx
          · have hz' : z = y := hz
            subst z
            exact hqy
      · exact Or.inr hqy
    · exact Or.inl hqx

end VasiuICM
#print axioms VasiuICM.localPair_basicOpen_punctured
