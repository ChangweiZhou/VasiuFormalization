import RequestProject.Vasiu.OriginalFullLocalFlatRestriction
import RequestProject.Vasiu.PinnedLocalCompletionFaithfullyFlat
import RequestProject.Vasiu.FaithfullyFlatNoetherianDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact remaining completion gate for the literal original full localization.
Both completion hypotheses are explicit. This reduction does not assert that
they have already been proved, and does not change any original target. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

abbrev originalFullLocalCompletion :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)

/-- Only two completion producers remain: Noetherianity of this exact completion,
and its flatness over the actual contracted coefficient localization. -/
theorem originalFullLocalization_noetherian_of_completion
    [IsNoetherianRing (originalFullLocalCompletion R P)]
    [Module.Flat (originalCoefficientLocalRing R P) (originalFullLocalCompletion R P)] :
    IsNoetherianRing (Localization.AtPrime P) := by
  letI : Module.Flat (Localization.AtPrime P) (originalFullLocalCompletion R P) :=
    originalFullLocalization_flat_of_coefficientFlat R P (originalFullLocalCompletion R P)
  letI : Module.FaithfullyFlat (Localization.AtPrime P) (originalFullLocalCompletion R P) :=
    VasiuICM.localCompletion_faithfullyFlat_of_flat (Localization.AtPrime P)
  exact VasiuICM.isNoetherianRing_of_faithfullyFlat
    (Localization.AtPrime P) (originalFullLocalCompletion R P)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_noetherian_of_completion
