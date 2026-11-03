import RequestProject.Vasiu.ActualAtPrimeDictionaryCarrier
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
example (p : ℕ) (hp : p.Prime)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime] :
    actualAtPrimeExpected p hp i Q = actualAtPrimeDirect p hp i Q :=
  actual_atPrime_dictionary_carrier p hp i Q
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_dictionary_carrier
