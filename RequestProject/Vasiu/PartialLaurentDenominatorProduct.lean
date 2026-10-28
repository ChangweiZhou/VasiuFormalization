import RequestProject.Vasiu.PartialLaurentMonomialDenominator

/-! The literal localization denominator is exactly the standard product of
coordinate variables indexed by J, not merely an associated element. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N))

theorem partialLaurentDenominatorNat_eq_sum :
    partialLaurentDenominatorNat N J = ∑ j ∈ J, Finsupp.single j 1 := by
  classical
  ext i
  simp [partialLaurentDenominatorNat,Finsupp.single_apply]

theorem partialLaurentDenominator_eq_prod (R : Type u) [CommRing R] :
    partialLaurentDenominator N J R = ∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin N) R) := by
  classical
  unfold partialLaurentDenominator
  rw [partialLaurentDenominatorNat_eq_sum,MvPolynomial.monomial_sum_one]
  rfl

end VasiuICM
#print axioms VasiuICM.partialLaurentDenominator_eq_prod
