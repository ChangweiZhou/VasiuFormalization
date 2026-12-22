import RequestProject.Vasiu.OriginalFullLocalFlatFromStages
import RequestProject.Vasiu.OriginalPrescribedCoefficientLocalProperties
import Mathlib.RingTheory.Unramified.Finite

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Flatness over the genuine local coefficient algebra implies flatness over
the original full localization, for any compatible module. The proof uses
actual unramified finite-stage algebras and existing local-stage representatives.
It does not import external completion or henselization code. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalFullLocalization_flat_of_coefficientFlat
    (M : Type*) [AddCommGroup M]
    [Module (originalCoefficientLocalRing R P) M]
    [Module (Localization.AtPrime P) M]
    [IsScalarTower (originalCoefficientLocalRing R P) (Localization.AtPrime P) M]
    [Module.Flat (originalCoefficientLocalRing R P) M] :
    Module.Flat (Localization.AtPrime P) M := by
  apply originalFullLocalization_flat_of_stage_restrictions R P M
  intro i
  letI : Module (originalStageLocalRing R P i) M :=
    Module.compHom M (originalStageLocalToFull R P i)
  letI : IsScalarTower (originalCoefficientLocalRing R P)
      (originalStageLocalRing R P i) M :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      change originalStageLocalToFull R P i
        (originalCoefficientLocalToStage R P i a) • x = a • x
      have hf := congrArg (fun f : originalCoefficientLocalRing R P →+*
        Localization.AtPrime P => f a) (originalCoefficientLocalToFull_factor R P i)
      change originalStageLocalToFull R P i
        (originalCoefficientLocalToStage R P i a) = originalCoefficientLocalToFull R P a at hf
      rw [hf]
      exact IsScalarTower.algebraMap_smul (Localization.AtPrime P) a x
  letI := originalStageLocal_essFiniteType R P i
  letI := originalStageLocal_formallyUnramified R P i
  exact Algebra.FormallyUnramified.flat_of_restrictScalars
    (originalCoefficientLocalRing R P) (originalStageLocalRing R P i) M

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_flat_of_coefficientFlat
