import RequestProject.Vasiu.FiniteStageLocalNumerical
import RequestProject.Vasiu.CoefficientLocalNumerical
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.PID

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree IsLocalRing
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

theorem finiteStageLocal_dimension_eq_parameter (h3 : IsUnit (3 : R)) :
    ringKrullDim (Localization.AtPrime Q) =
      ringKrullDim (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)) := by
  let q := finiteStageCoefficientPrime R i Q
  letI : IsNoetherianRing (Localization.AtPrime Q) := finiteStageLocal_noetherian_of_base R i Q h3
  letI : IsNoetherianRing (Localization.AtPrime q) := coefficientLocal_noetherian_of_base R q h3
  letI : Module.Flat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocal_flat R i Q
  letI : IsLocalHom (algebraMap (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)) :=
    finiteStageCoefficientLocal_isLocalHom R i Q
  have hs := flatLocal_maximalIdeal_height (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)
    (finiteStageCoefficientLocal_map_maximalIdeal R i Q)
  letI : Module.Flat (CoefficientParameterLocalRing R q) (Localization.AtPrime q) :=
    coefficientParameterLocal_flat R q h3
  letI : IsLocalHom (algebraMap (CoefficientParameterLocalRing R q) (Localization.AtPrime q)) :=
    coefficientParameterLocal_isLocalHom R q
  have hc := flatLocal_maximalIdeal_height (CoefficientParameterLocalRing R q) (Localization.AtPrime q)
    (coefficientParameterLocal_map_maximalIdeal R q h3)
  have h := hs.trans hc
  simpa only [maximalIdeal_height_eq_ringKrullDim] using!
    congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_dimension_eq_parameter
