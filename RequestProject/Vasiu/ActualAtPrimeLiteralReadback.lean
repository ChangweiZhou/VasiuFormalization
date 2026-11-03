import RequestProject.Vasiu.ActualAtPrimeDictionaryCarrier
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

theorem actual_atPrime_expected_literal :
    actualAtPrimeExpected p hp i Q =
      Localization.AtPrime (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) := by
  rfl

theorem actual_atPrime_direct_literal :
    actualAtPrimeDirect p hp i Q =
      Localization.AtPrime (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) := by
  rfl
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_expected_literal
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_direct_literal
