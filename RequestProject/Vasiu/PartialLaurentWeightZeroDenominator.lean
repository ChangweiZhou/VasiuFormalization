import RequestProject.Vasiu.PartialLaurentHomogeneousWeights
import RequestProject.Vasiu.PartialLaurentLocalization
import Mathlib.Algebra.MonoidAlgebra.Support

/-! Denominator clearing detects weight zero on the literal Laurent ring,
using injective translation of exponent supports rather than a domain or
reducedness assumption on the coefficient ring. -/
noncomputable section
universe u
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem partialLaurent_weightZero_of_cleared
    (f : PartialLaurentRing N J R) (n : ℕ)
    (h : f * (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R))^n ∈
      partialLaurentWeightComponent N J R (n * J.card : ℤ)) :
    f ∈ partialLaurentWeightComponent N J R 0 := by
  classical
  rw [partialLaurentPolynomialMap_denominator,AddMonoidAlgebra.single_pow,one_pow] at h
  intro e he
  have hsupport : e + n • partialLaurentDenominatorExponent N J ∈
      (f * AddMonoidAlgebra.single (n • partialLaurentDenominatorExponent N J) (1 : R)).coeff.support := by
    -- Mathlib v4.34: the support is read through `.coeff`.
    rw [AddMonoidAlgebra.support_coeff_mul_single f 1 (by intro y; simp)]
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩
  have hw := h _ hsupport
  simp only [map_add,map_nsmul,partialLaurentWeight_denominator,nsmul_eq_mul] at hw
  omega

end VasiuICM
#print axioms VasiuICM.partialLaurent_weightZero_of_cleared
