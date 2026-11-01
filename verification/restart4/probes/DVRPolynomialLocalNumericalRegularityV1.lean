import RequestProject.Vasiu.DVRPolynomialPrimeClassification
import RequestProject.Reuse.PolynomialGenericFibreLocalNumerical

/-! Numerical regularity at EVERY prime of the one-variable polynomial ring
over a DVR. Both generic- and special-fibre cases are produced, with no supplied
regularity hypothesis. -/
noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem dvrPolynomialLocal_generator_height_eq
    (q : Ideal O[X]) [q.IsPrime] :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime q)).height := by
  obtain hq | hq := dvrPolynomial_prime_contraction O q
  · exact PolynomialGenericFibre.genericFibreLocal_generator_height O q hq
  · letI : q.LiesOver (maximalIdeal O) := ⟨hq.symm⟩
    exact dvrPolynomial_allClosedFibre_generator_height_eq O q

end VasiuICM
#print axioms VasiuICM.dvrPolynomialLocal_generator_height_eq
