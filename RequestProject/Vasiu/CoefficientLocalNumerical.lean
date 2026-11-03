import RequestProject.Vasiu.CoefficientLocalNoetherian
import RequestProject.Vasiu.DVRPolynomialLocalNumericalRegularity
import RequestProject.Reuse.FlatLocalNumericalRegularityTransfer

noncomputable section
open IsLocalRing
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem coefficientLocal_generator_height_eq_of_dvr
    (q : Ideal (CoordinateRing R)) [q.IsPrime] (h3 : IsUnit (3 : R)) :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      Ideal.height (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) := by
  letI : IsNoetherianRing (Localization.AtPrime q) := coefficientLocal_noetherian_of_base R q h3
  letI : Algebra (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocalAlgebra R q
  letI : Module.Flat (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocal_flat R q h3
  letI : IsLocalHom (algebraMap (CoefficientParameterLocalRing R q) (Localization.AtPrime q)) :=
    coefficientParameterLocal_isLocalHom R q
  exact flatLocal_generator_height_eq (CoefficientParameterLocalRing R q) (Localization.AtPrime q)
    (coefficientParameterLocal_map_maximalIdeal R q h3)
    (dvrPolynomialLocal_generator_height_eq R (coefficientParameterPrime R q))
end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientLocal_generator_height_eq_of_dvr
