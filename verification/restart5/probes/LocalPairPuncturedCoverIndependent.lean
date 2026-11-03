import RequestProject.Reuse.LocalPairPuncturedCover
namespace VasiuICM
theorem localPair_basicOpen_punctured_independent
    {R : Type*} [CommRing R] [IsLocalRing R] (x y : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x, y} : Set R)) :
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) ∪
      (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum R)) =
      {q : PrimeSpectrum R | q ≠ IsLocalRing.closedPoint R} :=
  localPair_basicOpen_punctured x y hm
end VasiuICM
#print axioms VasiuICM.localPair_basicOpen_punctured
#print axioms VasiuICM.localPair_basicOpen_punctured_independent
