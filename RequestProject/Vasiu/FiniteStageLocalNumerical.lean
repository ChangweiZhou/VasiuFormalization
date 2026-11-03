import RequestProject.Vasiu.FiniteStageLocalNoetherian
import RequestProject.Reuse.FlatLocalNumericalRegularityTransfer

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree IsLocalRing
variable (R : Type) [CommRing R] [IsNoetherianRing R]

theorem finiteStageLocal_generator_height_eq_of_coefficient
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    [Q.IsPrime] (h3 : IsUnit (3 : R))
    (hA : ((maximalIdeal (FiniteStageCoefficientLocalRing R i Q)).spanFinrank : ℕ∞) =
      Ideal.height (R := FiniteStageCoefficientLocalRing R i Q)
        (maximalIdeal (FiniteStageCoefficientLocalRing R i Q))) :
    ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : ℕ∞) =
      Ideal.height (R := Localization.AtPrime Q) (maximalIdeal (Localization.AtPrime Q)) := by
  letI : IsNoetherianRing (Localization.AtPrime Q) := finiteStageLocal_noetherian_of_base R i Q h3
  letI : IsNoetherianRing (FiniteStageCoefficientLocalRing R i Q) :=
    coefficientLocal_noetherian_of_base R (finiteStageCoefficientPrime R i Q) h3
  letI : Algebra (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocalAlgebra R i Q
  letI : Module.Flat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocal_flat R i Q
  letI : IsLocalHom (algebraMap (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)) :=
    finiteStageCoefficientLocal_isLocalHom R i Q
  exact flatLocal_generator_height_eq (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)
    (finiteStageCoefficientLocal_map_maximalIdeal R i Q) hA
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_generator_height_eq_of_coefficient
