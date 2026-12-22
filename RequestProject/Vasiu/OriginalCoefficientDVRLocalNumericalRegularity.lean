import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers
import RequestProject.Vasiu.DVRPolynomialLocalNumericalRegularity
import RequestProject.Reuse.FlatLocalNumericalRegularityTransfer
import RequestProject.Vasiu.OriginalFullLocalDimensionTransfer

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Numerical regularity of actual coefficient and full local rings over a
DVR. The polynomial chart and all prime cases supply the coefficient criterion;
there is no regularity or geometric-health premise. -/
noncomputable section
open IsLocalRing
namespace VasiuICM.StandardModularIntegralLevelThree
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem originalCoefficientLocal_generator_height_eq
    (p : Ideal (CoordinateRing O)) [p.IsPrime] (h3 : IsUnit (3 : O)) :
    ((maximalIdeal (Localization.AtPrime p)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime p)).height := by
  letI := originalCoordinateRing_polynomialEtale O h3
  letI : IsNoetherianRing (CoordinateRing O) :=
    Algebra.FiniteType.isNoetherianRing (Polynomial O) (CoordinateRing O)
  letI := coefficientParameterLocal_flat O p h3
  letI : IsLocalHom (algebraMap (CoefficientParameterLocalRing O p) (Localization.AtPrime p)) :=
    coefficientParameterLocal_isLocalHom O p
  exact VasiuICM.flatLocal_generator_height_eq (CoefficientParameterLocalRing O p)
    (Localization.AtPrime p) (coefficientParameterLocal_map_maximalIdeal O p h3)
    (VasiuICM.dvrPolynomialLocal_generator_height_eq O (coefficientParameterPrime O p))

end VasiuICM.StandardModularIntegralLevelThree
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem originalFullLocalization_dvr_generator_height_eq
    (P : Ideal (originalPrescribedDrinfeldLimitRing O)) [P.IsPrime]
    (h3 : IsUnit (3 : O)) :
    ((maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime P)).height := by
  exact originalFullLocalization_generator_height_eq O P h3
    (originalCoefficientLocal_generator_height_eq O (originalCoefficientPrime O P) h3)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoefficientLocal_generator_height_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_dvr_generator_height_eq
