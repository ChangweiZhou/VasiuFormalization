import RequestProject.Vasiu.ActualModularFiniteStageLocalDimension
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStage_contracted_special_height_two
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    (p : Polynomial (basePrime p hp).localRing) ∈ (coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) ∧ (coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)).height = 2 := by
  letI := modularBasePrime_discreteValuationRing p hp
  have h3 := modularBasePrime_three_isUnit p hp h5
  have hpC : (p : CoordinateRing ((basePrime p hp).localRing)) ∈ (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q) := by
    change algebraMap (CoordinateRing ((basePrime p hp).localRing)) _ (p : CoordinateRing ((basePrime p hp).localRing)) ∈ Q
    simpa only [map_natCast] using! hpQ
  have hpP : (p : ((basePrime p hp).localRing)[X]) ∈ (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) := by
    change algebraMap ((basePrime p hp).localRing)[X] (CoordinateRing ((basePrime p hp).localRing)) (p : ((basePrime p hp).localRing)[X]) ∈ (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)
    simpa only [map_natCast] using! hpC
  have hdim : ringKrullDim (CoefficientParameterLocalRing ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) = 2 :=
    (finiteStageLocal_dimension_eq_parameter ((basePrime p hp).localRing) i Q h3).symm.trans
      (actualModularFiniteStageLocal_dimension_eq_two p hp h5 i Q hd)
  have hh : (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)).height = 2 := by
    have he := (IsLocalization.AtPrime.ringKrullDim_eq_height (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) (CoefficientParameterLocalRing ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))).symm.trans hdim
    exact WithBot.coe_injective he
  exact ⟨hpP, hh⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_contracted_special_height_two
