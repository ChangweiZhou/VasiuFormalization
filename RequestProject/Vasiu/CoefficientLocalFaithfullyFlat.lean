import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem coefficientParameterLocal_faithfullyFlat
    (q : Ideal (CoordinateRing R)) [q.IsPrime] (h3 : IsUnit (3 : R)) :
    Module.FaithfullyFlat (CoefficientParameterLocalRing R q) (Localization.AtPrime q) := by
  letI : Algebra (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocalAlgebra R q
  letI : Module.Flat (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocal_flat R q h3
  letI : IsLocalHom (algebraMap (CoefficientParameterLocalRing R q) (Localization.AtPrime q)) :=
    coefficientParameterLocal_isLocalHom R q
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientParameterLocal_faithfullyFlat
