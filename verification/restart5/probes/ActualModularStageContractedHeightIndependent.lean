import RequestProject.Vasiu.ActualModularStageContractedHeight
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
example
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    (p : Polynomial (basePrime p hp).localRing) ∈ (coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) ∧ (coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)).height = 2 := actualModularStage_contracted_special_height_two p hp h5 i Q hpQ hd
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_contracted_special_height_two
