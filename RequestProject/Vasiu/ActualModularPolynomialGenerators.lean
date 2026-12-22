import RequestProject.Vasiu.PolynomialPrescribedGenerator
import RequestProject.Vasiu.StandardModularPrimeArithmetic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial

theorem actualModularPolynomial_exists_prime_generators
    (p : ℕ) (hp : p.Prime)
    (q : Ideal (Polynomial (basePrime p hp).localRing))
    (hmq : (maximalIdeal (basePrime p hp).localRing).map Polynomial.C ≤ q) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      q = Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} := by
  letI := modularBasePrime_discreteValuationRing p hp
  obtain ⟨f, hf⟩ := dvrPolynomial_exists_two_generators_prescribed
    (basePrime p hp).localRing (p : (basePrime p hp).localRing)
    (modularBasePrime_maximalIdeal p hp) q hmq
  exact ⟨f, by simpa only [map_natCast] using! hf⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomial_exists_prime_generators
