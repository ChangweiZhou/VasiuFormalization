import RequestProject.Reuse.FlatRegularPair
import RequestProject.Reuse.QuotSMulRegularEq
import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open IsLocalRing Polynomial StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

theorem finiteStage_regularPair_of_polynomialLocal
    (h3 : IsUnit (3 : R)) (n : ℕ) (f : R[X])
    (hmP : maximalIdeal (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) = Ideal.span {(n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))), algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f})
    (hxP : IsSMulRegular (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) (n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))))
    (hyP : IsSMulRegular (QuotSMulTop (n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))) (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)) :
      let yc := coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)
      let yl := finiteStageCoefficientLocalMap R i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing R i Q) = Ideal.span {(n : (FiniteStageCoefficientLocalRing R i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing R i Q) (n : (FiniteStageCoefficientLocalRing R i Q)) ∧ IsSMulRegular (QuotSMulTop (n : (FiniteStageCoefficientLocalRing R i Q)) (FiniteStageCoefficientLocalRing R i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(n : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (n : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (n : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl := by
  letI : Module.Flat (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) (FiniteStageCoefficientLocalRing R i Q) := coefficientParameterLocal_flat R (finiteStageCoefficientPrime R i Q) h3
  have hc := flat_regularPair (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) (FiniteStageCoefficientLocalRing R i Q) (n : (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q))) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f) hxP hyP
  have hxC : IsSMulRegular (FiniteStageCoefficientLocalRing R i Q) (n : (FiniteStageCoefficientLocalRing R i Q)) := by simpa only [map_natCast] using! hc.1
  have hyC := quotSMulTop_regular_of_eq (FiniteStageCoefficientLocalRing R i Q) _ (n : (FiniteStageCoefficientLocalRing R i Q))
    (coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)) (map_natCast _ n) hc.2
  have hmC : maximalIdeal (FiniteStageCoefficientLocalRing R i Q) = Ideal.span
      {(n : (FiniteStageCoefficientLocalRing R i Q)), coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)} := by
    have he := congrArg (Ideal.map (algebraMap (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) (FiniteStageCoefficientLocalRing R i Q))) hmP
    rw [coefficientParameterLocal_map_maximalIdeal R (finiteStageCoefficientPrime R i Q) h3] at he
    simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] using! he
  letI : Module.Flat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) := finiteStageCoefficientLocal_flat R i Q
  have hl := flat_regularPair (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) (n : (FiniteStageCoefficientLocalRing R i Q))
    (coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)) hxC hyC
  have hxL : IsSMulRegular (Localization.AtPrime Q) (n : (Localization.AtPrime Q)) := by simpa only [map_natCast] using! hl.1
  have hyL := quotSMulTop_regular_of_eq (Localization.AtPrime Q) _ (n : (Localization.AtPrime Q))
    (finiteStageCoefficientLocalMap R i Q
      (coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f))) (map_natCast _ n) hl.2
  have hmL : maximalIdeal (Localization.AtPrime Q) = Ideal.span {(n : (Localization.AtPrime Q)), (finiteStageCoefficientLocalMap R i Q
      (coefficientParameterLocalMap R (finiteStageCoefficientPrime R i Q) (algebraMap R[X] (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) f)))} := by
    have he := congrArg (Ideal.map (algebraMap (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q))) hmC
    rw [finiteStageCoefficientLocal_map_maximalIdeal R i Q] at he
    simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] using! he
  exact ⟨hmC, hxC, hyC, hmL, hxL, hyL⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStage_regularPair_of_polynomialLocal
