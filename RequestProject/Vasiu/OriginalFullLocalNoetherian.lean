import RequestProject.Vasiu.OriginalFullLocalCompletionReduction
import RequestProject.Vasiu.OriginalPrescribedFullLocalMaximalIdeal
import RequestProject.Reuse.NYLLCompletion.ChangeBase
import RequestProject.Reuse.NYLLCompletion.FreeModuleFlat
import RequestProject.Reuse.NYLLCompletion.NoetherianOfQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-ring consumer of the approved pinned NYLL completion dependencies.
The two completion producers concern exactly the completion of the original
full localization. Focused verification receipts are stored separately.
No original carrier, local map, test class, or target predicate is replaced.
NYLL pin: 8c1b16d10afaca09e0dc72753c6575e230d31a55; source adaptation and its
own pinned-compatible completion prerequisites retain separate verification receipts. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

/-- Noetherianity of the completion of the SAME original full local ring. -/
theorem originalFullLocalCompletion_isNoetherianRing (h3 : IsUnit (3 : R)) :
    IsNoetherianRing (originalFullLocalCompletion R P) := by
  letI : IsNoetherianRing
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)) :=
    inferInstanceAs (IsNoetherianRing (ResidueField (Localization.AtPrime P)))
  exact AdicCompletion.isNoetherianRing_of_noetherian_quotient
    (maximalIdeal (Localization.AtPrime P))
    (originalFullLocalization_maximalIdeal_fg R P h3)

/-- Flatness is first obtained over the actual contracted coefficient local
ring, then transported along the genuine extended-ideal completion equivalence. -/
theorem originalFullLocalCompletion_coefficientFlat (h3 : IsUnit (3 : R)) :
    Module.Flat (originalCoefficientLocalRing R P) (originalFullLocalCompletion R P) := by
  letI := originalCoefficientLocal_noetherian R P h3
  letI := originalFullLocalization_coefficientFlat R P
  have hmax : (maximalIdeal (originalCoefficientLocalRing R P)).map
      (algebraMap (originalCoefficientLocalRing R P) (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) :=
    originalFullLocalization_map_maximalIdeal R P
  let e : AdicCompletion (maximalIdeal (originalCoefficientLocalRing R P))
      (Localization.AtPrime P) ≃ₗ[originalCoefficientLocalRing R P]
      originalFullLocalCompletion R P := by
    change AdicCompletion (maximalIdeal (originalCoefficientLocalRing R P))
        (Localization.AtPrime P) ≃ₗ[originalCoefficientLocalRing R P]
      AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)
    rw [← hmax]
    exact AdicCompletion.mapIdealEquiv (Localization.AtPrime P)
      (maximalIdeal (originalCoefficientLocalRing R P)) (Localization.AtPrime P)
  exact (Module.Flat.equiv_iff e).mp
    (AdicCompletion.flat_maximalIdeal_of_flat (Localization.AtPrime P))

/-- Both previously explicit completion gates are discharged by their
constructed producers; the conclusion is the original localization itself. -/
theorem originalFullLocalization_isNoetherianRing (h3 : IsUnit (3 : R)) :
    IsNoetherianRing (Localization.AtPrime P) := by
  letI := originalFullLocalCompletion_isNoetherianRing R P h3
  letI := originalFullLocalCompletion_coefficientFlat R P h3
  exact originalFullLocalization_noetherian_of_completion R P

/-- Noetherianity of the stalk of the literal original full scheme. -/
theorem originalPrescribedDrinfeldLimitScheme_stalk_noetherian
    (h3 : IsUnit (3 : R)) (x : originalPrescribedDrinfeldLimitScheme R) :
    IsNoetherianRing ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x) := by
  letI := originalFullLocalization_isNoetherianRing R x.asIdeal h3
  exact isNoetherianRing_of_ringEquiv (Localization.AtPrime x.asIdeal)
    (Spec.stalkIso (originalPrescribedDrinfeldLimitRing R) x).commRingCatIsoToRingEquiv.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalCompletion_isNoetherianRing
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalCompletion_coefficientFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_isNoetherianRing
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitScheme_stalk_noetherian
