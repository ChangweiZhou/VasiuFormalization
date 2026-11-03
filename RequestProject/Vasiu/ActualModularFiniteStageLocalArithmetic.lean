import RequestProject.Vasiu.ActualModularCoefficientLocalArithmetic
import RequestProject.Vasiu.FiniteStageLocalNumerical
import RequestProject.Vasiu.FiniteStageLocalNatCastPower

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]

include h5 in
theorem actualModularFiniteStageLocal_noetherian :
    IsNoetherianRing (Localization.AtPrime Q) := by
  letI := modularBasePrime_discreteValuationRing p hp
  exact finiteStageLocal_noetherian_of_base (basePrime p hp).localRing i Q
    (modularBasePrime_three_isUnit p hp h5)

include h5 in
theorem actualModularFiniteStageLocal_generator_height_eq :
    ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : ℕ∞) =
      Ideal.height (R := Localization.AtPrime Q) (maximalIdeal (Localization.AtPrime Q)) := by
  let O := (basePrime p hp).localRing
  letI := modularBasePrime_discreteValuationRing p hp
  exact finiteStageLocal_generator_height_eq_of_coefficient O i Q
    (modularBasePrime_three_isUnit p hp h5)
    (actualModularCoefficientLocal_generator_height_eq p hp h5 (finiteStageCoefficientPrime O i Q))

theorem actualModularFiniteStageLocal_prime_readback :
    finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q
      (p : FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q) =
        (p : Localization.AtPrime Q) := map_natCast _ p

include h5 in
theorem actualModularFiniteStageLocal_prime_not_mem_square :
    (p : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  let O := (basePrime p hp).localRing
  exact finiteStageLocal_natCast_not_mem_pow O i Q p 2
    (actualModularCoefficientLocal_prime_not_mem_square p hp h5 (finiteStageCoefficientPrime O i Q))

include h5 in
theorem actualModularFiniteStageLocal_prime_not_mem_pow :
    (p : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ p := by
  intro h
  exact actualModularFiniteStageLocal_prime_not_mem_square p hp h5 i Q
    (Ideal.pow_le_pow_right hp.two_le h)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_noetherian
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_generator_height_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_prime_readback
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_prime_not_mem_square
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_prime_not_mem_pow
