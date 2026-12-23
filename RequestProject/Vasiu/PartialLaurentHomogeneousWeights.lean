import RequestProject.Vasiu.PartialLaurentWeightGrading
import RequestProject.Vasiu.PartialLaurentMonomialDenominator
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact polynomial total-degree and Laurent integer-weight comparison,
including genuine homogeneous numerator representatives of weight-zero
Laurent monomials. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N))

@[simp] theorem partialLaurentWeight_natExponent (d : Fin N →₀ ℕ) :
    partialLaurentWeight N J (partialLaurentNatExponent N J d) = (d.degree : ℤ) := by
  simp [partialLaurentWeight,partialLaurentNatExponent,Finsupp.degree_eq_sum]

@[simp] theorem partialLaurentWeight_denominator :
    partialLaurentWeight N J (partialLaurentDenominatorExponent N J) = (J.card : ℤ) := by
  classical
  simp [partialLaurentWeight,partialLaurentDenominatorExponent]

variable (R : Type u) [CommRing R]
theorem partialLaurentPolynomialMap_homogeneous (n : ℕ) (p : MvPolynomial (Fin N) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin N) R n) :
    partialLaurentPolynomialMap N J R p ∈ partialLaurentWeightComponent N J R (n : ℤ) := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at hp
  change ∀ d ∈ p.support, d.degree = n at hp
  intro e he
  change e ∈ (Finsupp.mapDomain (partialLaurentNatExponent N J) p.coeff).support at he
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  rw [partialLaurentWeight_natExponent,hp d hd]

theorem partialLaurentWeightZero_homogeneousNumerator
    (e : partialLaurentExponent N J) (he : partialLaurentWeight N J e = 0) (r : R) :
    ∃ (n : ℕ) (d : Fin N →₀ ℕ),
      e + n • partialLaurentDenominatorExponent N J = partialLaurentNatExponent N J d ∧
      MvPolynomial.monomial d r ∈ MvPolynomial.homogeneousSubmodule (Fin N) R (n * J.card) := by
  obtain ⟨n,d,hd⟩ := partialLaurentExponent_represent N J e
  refine ⟨n,d,hd,MvPolynomial.isHomogeneous_monomial r ?_⟩
  have hw := congrArg (partialLaurentWeight N J) hd
  simp only [map_add,map_nsmul,he,zero_add,partialLaurentWeight_denominator,
    partialLaurentWeight_natExponent,nsmul_eq_mul] at hw
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_mul] using! hw.symm

end VasiuICM
#print axioms VasiuICM.partialLaurentPolynomialMap_homogeneous
#print axioms VasiuICM.partialLaurentWeightZero_homogeneousNumerator
