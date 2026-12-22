import RequestProject.Vasiu.PolynomialIntegralGrading
import RequestProject.Vasiu.PartialLaurentLocalization
import RequestProject.Vasiu.PartialLaurentHomogeneousWeights

noncomputable section
universe u
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem partialLaurentPolynomialMap_integral_homogeneous
    (n : ℤ) (p : MvPolynomial (Fin N) R)
    (hp : p ∈ polynomialIntegralPiece (Fin N) R n) :
    algebraMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) p ∈
      partialLaurentWeightComponent N J R n := by
  change partialLaurentPolynomialMap N J R p ∈ _
  cases n with
  | ofNat n => exact partialLaurentPolynomialMap_homogeneous N J R n p hp
  | negSucc n =>
      have hp0 : p = 0 := hp
      subst p
      simpa only [map_zero] using!
        (zero_mem (partialLaurentWeightComponent N J R (Int.negSucc n)))

end VasiuICM
#print axioms VasiuICM.partialLaurentPolynomialMap_integral_homogeneous
