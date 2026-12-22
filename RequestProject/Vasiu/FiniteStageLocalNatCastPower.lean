import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
import RequestProject.Reuse.FaithfullyFlatMaximalPower

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree IsLocalRing
variable (R : Type) [CommRing R]

theorem finiteStageLocal_natCast_not_mem_pow
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    [Q.IsPrime] (n k : ℕ)
    (hn : (n : FiniteStageCoefficientLocalRing R i Q) ∉
      maximalIdeal (FiniteStageCoefficientLocalRing R i Q) ^ k) :
    (n : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ k := by
  letI : Algebra (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocalAlgebra R i Q
  letI : Module.FaithfullyFlat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocal_faithfullyFlat R i Q
  have h := faithfullyFlat_not_mem_maximalIdeal_pow
    (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)
    (finiteStageCoefficientLocal_map_maximalIdeal R i Q)
    (n : FiniteStageCoefficientLocalRing R i Q) k hn
  simpa only [map_natCast] using! h
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_natCast_not_mem_pow
