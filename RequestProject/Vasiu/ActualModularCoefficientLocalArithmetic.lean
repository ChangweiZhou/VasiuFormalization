import RequestProject.Vasiu.CoefficientLocalNoetherian
import RequestProject.Vasiu.CoefficientLocalNumerical
import RequestProject.Vasiu.CoefficientLocalNatCastPower
import RequestProject.Vasiu.ActualModularPolynomialLocalArithmetic
import RequestProject.Vasiu.ActualModularStageArithmetic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (q : Ideal (CoordinateRing (basePrime p hp).localRing)) [q.IsPrime]

include h5 in
theorem actualModularCoefficientLocal_noetherian :
    IsNoetherianRing (Localization.AtPrime q) := by
  letI := modularBasePrime_discreteValuationRing p hp
  exact coefficientLocal_noetherian_of_base (basePrime p hp).localRing q
    (modularBasePrime_three_isUnit p hp h5)

include h5 in
theorem actualModularCoefficientLocal_generator_height_eq :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      Ideal.height (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) := by
  letI := modularBasePrime_discreteValuationRing p hp
  exact coefficientLocal_generator_height_eq_of_dvr (basePrime p hp).localRing q
    (modularBasePrime_three_isUnit p hp h5)

theorem actualModularCoefficientLocal_prime_readback :
    coefficientParameterLocalMap (basePrime p hp).localRing q
      (p : CoefficientParameterLocalRing (basePrime p hp).localRing q) =
        (p : Localization.AtPrime q) := map_natCast _ p

include h5 in
theorem actualModularCoefficientLocal_prime_not_mem_square :
    (p : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ 2 :=
  coefficientLocal_natCast_not_mem_pow (basePrime p hp).localRing q
    (modularBasePrime_three_isUnit p hp h5) p 2
    (actualModularPolynomialLocal_prime_not_mem_square p hp
      (coefficientParameterPrime (basePrime p hp).localRing q))

include h5 in
theorem actualModularCoefficientLocal_prime_not_mem_pow :
    (p : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ p := by
  intro h
  exact actualModularCoefficientLocal_prime_not_mem_square p hp h5 q
    (Ideal.pow_le_pow_right hp.two_le h)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularCoefficientLocal_noetherian
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularCoefficientLocal_generator_height_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularCoefficientLocal_prime_readback
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularCoefficientLocal_prime_not_mem_square
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularCoefficientLocal_prime_not_mem_pow
