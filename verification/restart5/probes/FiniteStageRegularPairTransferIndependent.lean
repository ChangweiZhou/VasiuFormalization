import RequestProject.Vasiu.FiniteStageRegularPairTransfer
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open IsLocalRing Polynomial StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

example
    (h3 : IsUnit (3 : R)) (n : ℕ) (f : R[X])
    (hmP : maximalIdeal (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) = Ideal.span {(n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))), algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f})
    (hxP : IsSMulRegular (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) (n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))))
    (hyP : IsSMulRegular (QuotSMulTop (n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))) (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)) :
      let yc := coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)
      let yl := finiteStageCoefficientLocalMap R i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing R i Q) = Ideal.span {(n : (FiniteStageCoefficientLocalRing R i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing R i Q) (n : (FiniteStageCoefficientLocalRing R i Q)) ∧ IsSMulRegular (QuotSMulTop (n : (FiniteStageCoefficientLocalRing R i Q)) (FiniteStageCoefficientLocalRing R i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(n : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (n : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (n : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl := finiteStage_regularPair_of_polynomialLocal R i Q h3 n f hmP hxP hyP
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStage_regularPair_of_polynomialLocal
