import RequestProject.Vasiu.ActualModularStageContractedHeight
import RequestProject.Reuse.DVRPolynomialHeightTwoMaximal
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStage_contracted_special_isMaximal
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    (coefficientParameterPrime (basePrime p hp).localRing
      (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)).IsMaximal := by
  letI := modularBasePrime_discreteValuationRing p hp
  have hpair := actualModularStage_contracted_special_height_two p hp h5 i Q hpQ hd
  have hmq : (maximalIdeal (basePrime p hp).localRing).map Polynomial.C ≤
      coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) := by
    rw [modularBasePrime_maximalIdeal p hp, Ideal.map_span, Set.image_singleton, map_natCast]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hpair.1
  exact dvrPolynomial_height_two_isMaximal (basePrime p hp).localRing _ hmq hpair.2
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_contracted_special_isMaximal
