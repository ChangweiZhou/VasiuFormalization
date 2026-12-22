import RequestProject.Vasiu.CoefficientLocalFaithfullyFlat
import RequestProject.Reuse.FaithfullyFlatMaximalPower

noncomputable section
open IsLocalRing
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem coefficientLocal_natCast_not_mem_pow
    (q : Ideal (CoordinateRing R)) [q.IsPrime] (h3 : IsUnit (3 : R)) (n k : ℕ)
    (hn : (n : CoefficientParameterLocalRing R q) ∉ maximalIdeal (CoefficientParameterLocalRing R q) ^ k) :
    (n : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ k := by
  letI : Algebra (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocalAlgebra R q
  letI : Module.FaithfullyFlat (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocal_faithfullyFlat R q h3
  have h := faithfullyFlat_not_mem_maximalIdeal_pow
    (CoefficientParameterLocalRing R q) (Localization.AtPrime q)
    (coefficientParameterLocal_map_maximalIdeal R q h3)
    (n : CoefficientParameterLocalRing R q) k hn
  simpa only [map_natCast] using! h
end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientLocal_natCast_not_mem_pow
