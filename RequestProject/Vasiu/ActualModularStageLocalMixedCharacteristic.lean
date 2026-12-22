import RequestProject.Vasiu.FiniteStageLocalCharacteristicZero
import RequestProject.Vasiu.StandardModularPrimeArithmetic
import RequestProject.Vasiu.ActualModularStageArithmetic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]

theorem actualModularStageLocal_charZero (h5 : 5 ≤ p) :
    CharZero (Localization.AtPrime Q) := by
  letI := modularBasePrime_discreteValuationRing p hp
  letI := modularBasePrime_charZero p hp
  exact finiteStageLocal_charZero (basePrime p hp).localRing i Q
    (modularBasePrime_three_isUnit p hp h5)

theorem actualModularStageLocal_prime_mem_maximal
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q) :
    (p : Localization.AtPrime Q) ∈ maximalIdeal (Localization.AtPrime Q) := by
  simpa only [map_natCast] using!
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q
      (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)).mpr hpQ

theorem actualModularStageLocal_residue_charP
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q) :
    CharP (ResidueField (Localization.AtPrime Q)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  have h := (residue_eq_zero_iff (p : Localization.AtPrime Q)).mpr
    (actualModularStageLocal_prime_mem_maximal p hp i Q hpQ)
  simpa only [map_natCast] using! h
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageLocal_charZero
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageLocal_prime_mem_maximal
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageLocal_residue_charP
