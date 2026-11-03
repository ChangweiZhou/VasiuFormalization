import RequestProject.Vasiu.ActualRawQuotientRegularity
noncomputable section
set_option autoImplicit false
namespace VasiuICM.StandardModularIntegralComponentBase
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open ModularCurveLiteralSemantics IsLocalRing Polynomial

/-- Produces the same witness and first three donor certificates; only the final
quotient-regularity dictionary presentation is converted by the checked raw iff. -/
theorem actualModularContractedPolynomialLocal_exists_regular_pair :
∀ (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
 (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
 (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]
 (hpQ : (p : (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ∈ Q)
 (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)),
 ∃ f : Polynomial ((basePrime p hp).localRing),
 (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) = Ideal.span {(p : Polynomial ((basePrime p hp).localRing)), f} ∧
 maximalIdeal (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) = Ideal.span {(p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))), algebraMap (Polynomial ((basePrime p hp).localRing)) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) f} ∧
 IsSMulRegular (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) (p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) ∧
 IsSMulRegular (QuotSMulTop (p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) (algebraMap (Polynomial ((basePrime p hp).localRing)) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) f) := by
  intro p hp h5 i Q instQ hpQ hd
  have hc := actualModularStage_contracted_special_height_two p hp h5 i Q hpQ hd
  have hdonor := actualModularPolynomialLocal_exists_regular_pair p hp h5
    (coefficientParameterPrime ((basePrime p hp).localRing)
      (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) hc.1 hc.2
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, hf.2.1, hf.2.2.1, ?_⟩
  exact (@actualRaw_quotientRegularity_iff p hp h5 i Q instQ hpQ hd f).mp hf.2.2.2
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularContractedPolynomialLocal_exists_regular_pair
