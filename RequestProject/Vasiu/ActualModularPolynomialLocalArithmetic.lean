import RequestProject.Vasiu.DVRPolynomialPrescribedNotSquare
import RequestProject.Vasiu.DVRPolynomialLocalNumericalRegularity
import RequestProject.Vasiu.StandardModularPrimeArithmetic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
variable (p : ℕ) (hp : p.Prime)
variable (q : Ideal (Polynomial (basePrime p hp).localRing)) [q.IsPrime]

theorem actualModularPolynomialLocal_noetherian :
    IsNoetherianRing (Localization.AtPrime q) := by
  letI := modularBasePrime_discreteValuationRing p hp
  infer_instance

theorem actualModularPolynomialLocal_generator_height_eq :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      Ideal.height (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) := by
  letI := modularBasePrime_discreteValuationRing p hp
  exact dvrPolynomialLocal_generator_height_eq (basePrime p hp).localRing q

theorem actualModularPolynomialLocal_prime_not_mem_square :
    (p : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ 2 := by
  letI := modularBasePrime_discreteValuationRing p hp
  letI := modularBasePrime_charZero p hp
  have hn : (p : (basePrime p hp).localRing) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h := dvrPolynomial_prescribed_not_mem_local_square
    (basePrime p hp).localRing (p : (basePrime p hp).localRing)
    (modularBasePrime_maximalIdeal p hp) hn q
  simpa only [map_natCast] using! h

theorem actualModularPolynomialLocal_prime_not_mem_pow :
    (p : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ p := by
  intro h
  exact actualModularPolynomialLocal_prime_not_mem_square p hp q
    (Ideal.pow_le_pow_right hp.two_le h)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_noetherian
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_generator_height_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_prime_not_mem_square
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_prime_not_mem_pow
