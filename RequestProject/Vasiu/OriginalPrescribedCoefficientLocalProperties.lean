import RequestProject.Vasiu.OriginalPrescribedCoefficientLocalTowers
import RequestProject.Vasiu.OriginalPrescribedDrinfeldLimitFlatSurjective
import RequestProject.Vasiu.OriginalLevelThreeCoefficientSmooth
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RingHom.Flat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Flatness of the actual full localization and essential finite-type,
unramified local stage algebras over its contracted coefficient localization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalStageLocal_essFiniteType (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra.EssFiniteType (originalCoefficientLocalRing R P) (originalStageLocalRing R P i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  have he : (algebraMap (CoordinateRing R) D.carrier).Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (D.coefficientSpec_finiteEtale i.property).2
  letI : Algebra.Etale (CoordinateRing R) D.carrier := RingHom.etale_algebraMap.mp he
  letI : Algebra.EssFiniteType (CoordinateRing R) (originalStageLocalRing R P i) :=
    Algebra.EssFiniteType.comp (CoordinateRing R) D.carrier (originalStageLocalRing R P i)
  exact Algebra.EssFiniteType.of_comp (CoordinateRing R) (originalCoefficientLocalRing R P)
    (originalStageLocalRing R P i)

theorem originalStageLocal_formallyUnramified (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra.FormallyUnramified (originalCoefficientLocalRing R P) (originalStageLocalRing R P i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI := originalPrescribedStage_formallyEtale R i
  letI : Algebra.FormallyUnramified (CoordinateRing R) (originalStageLocalRing R P i) :=
    Algebra.FormallyUnramified.comp (CoordinateRing R) D.carrier (originalStageLocalRing R P i)
  exact Algebra.FormallyUnramified.of_restrictScalars (CoordinateRing R)
    (originalCoefficientLocalRing R P) (originalStageLocalRing R P i)

theorem originalFullLocalization_coefficientFlat :
    Module.Flat (originalCoefficientLocalRing R P) (Localization.AtPrime P) := by
  have hf : (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R)).Flat := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mp
    change Flat (Spec.map (originalPrescribedLimitCoefficientHom R))
    rw [originalPrescribedLimitCoefficientHom, Spec.map_preimage]
    exact originalPrescribedDrinfeldLimitBase_flat R
  letI : Module.Flat (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R) :=
    RingHom.flat_algebraMap_iff.mp hf
  letI : Module.Flat (CoordinateRing R) (Localization.AtPrime P) := inferInstance
  exact (Module.flat_iff_of_isLocalization (originalCoefficientLocalRing R P)
    (originalCoefficientPrime R P).primeCompl (Localization.AtPrime P)).mpr inferInstance

theorem originalCoefficientLocal_noetherian [IsNoetherianRing R] (h3 : IsUnit (3 : R)) :
    IsNoetherianRing (originalCoefficientLocalRing R P) := by
  letI := originalCoordinateRing_smooth R h3
  letI : IsNoetherianRing (CoordinateRing R) :=
    Algebra.FiniteType.isNoetherianRing R (CoordinateRing R)
  infer_instance

theorem originalStageLocal_map_maximalIdeal (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (IsLocalRing.maximalIdeal (originalCoefficientLocalRing R P)).map
      (originalCoefficientLocalToStage R P i) =
        IsLocalRing.maximalIdeal (originalStageLocalRing R P i) := by
  letI := originalStageLocal_essFiniteType R P i
  letI := originalStageLocal_formallyUnramified R P i
  letI : IsLocalHom (algebraMap (originalCoefficientLocalRing R P)
      (originalStageLocalRing R P i)) := originalCoefficientLocalToStage_isLocalHom R P i
  exact Algebra.FormallyUnramified.map_maximalIdeal

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_coefficientFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_map_maximalIdeal
