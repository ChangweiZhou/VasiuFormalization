import RequestProject.Vasiu.OriginalFullLocalNoetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Dimension and maximal-ideal generator transfer for the actual contracted
coefficient localization and actual full localization. The final implication
retains the coefficient numerical regularity criterion as an explicit premise;
this file does not assert that an arbitrary Noetherian coefficient base is
regular, or that stalk Noetherianity implies locally Noetherian neighborhoods. -/
noncomputable section
open IsLocalRing
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

/-- The actual flat local map has zero-dimensional closed fibre because its
extended maximal ideal is precisely the full maximal ideal. -/
theorem originalFullLocalization_maximalIdeal_height (h3 : IsUnit (3 : R)) :
    (maximalIdeal (Localization.AtPrime P)).height =
      (maximalIdeal (originalCoefficientLocalRing R P)).height := by
  letI := originalCoefficientLocal_noetherian R P h3
  letI := originalFullLocalization_isNoetherianRing R P h3
  letI := originalFullLocalization_coefficientFlat R P
  letI : IsLocalHom (algebraMap (originalCoefficientLocalRing R P)
      (Localization.AtPrime P)) := originalCoefficientLocalToFull_isLocalHom R P
  have hmap : (maximalIdeal (originalCoefficientLocalRing R P)).map
      (algebraMap (originalCoefficientLocalRing R P) (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) :=
    originalFullLocalization_map_maximalIdeal R P
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal (originalCoefficientLocalRing R P))
    (maximalIdeal (Localization.AtPrime P))
  rw [hmap, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  exact h

/-- Krull dimensions of these same two local rings agree. -/
theorem originalFullLocalization_ringKrullDim (h3 : IsUnit (3 : R)) :
    ringKrullDim (Localization.AtPrime P) =
      ringKrullDim (originalCoefficientLocalRing R P) := by
  calc
    ringKrullDim (Localization.AtPrime P) =
        ((maximalIdeal (Localization.AtPrime P)).height : WithBot ℕ∞) :=
      (maximalIdeal_height_eq_ringKrullDim).symm
    _ = ((maximalIdeal (originalCoefficientLocalRing R P)).height : WithBot ℕ∞) :=
      congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        (originalFullLocalization_maximalIdeal_height R P h3)
    _ = ringKrullDim (originalCoefficientLocalRing R P) :=
      maximalIdeal_height_eq_ringKrullDim

/-- Actual coefficient generators generate the full maximal ideal. -/
theorem originalFullLocalization_maximalIdeal_spanFinrank_le (h3 : IsUnit (3 : R)) :
    (maximalIdeal (Localization.AtPrime P)).spanFinrank ≤
      (maximalIdeal (originalCoefficientLocalRing R P)).spanFinrank := by
  letI := originalCoefficientLocal_noetherian R P h3
  rw [← originalFullLocalization_map_maximalIdeal R P]
  exact Ideal.spanFinrank_map_le_of_fg (originalCoefficientLocalToFull R P)
    (maximalIdeal (originalCoefficientLocalRing R P)).fg_of_isNoetherianRing

/-- Transfer of the genuine numerical regular-local criterion. Producing its
coefficient premise for the arithmetic base is a separate mathematical task. -/
theorem originalFullLocalization_generator_height_eq (h3 : IsUnit (3 : R))
    (hA : ((maximalIdeal (originalCoefficientLocalRing R P)).spanFinrank : ℕ∞) =
      (maximalIdeal (originalCoefficientLocalRing R P)).height) :
    ((maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime P)).height := by
  letI := originalFullLocalization_isNoetherianRing R P h3
  apply le_antisymm
  · calc
      ((maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ∞) ≤
          ((maximalIdeal (originalCoefficientLocalRing R P)).spanFinrank : ℕ∞) :=
        Nat.cast_le.mpr (originalFullLocalization_maximalIdeal_spanFinrank_le R P h3)
      _ = (maximalIdeal (originalCoefficientLocalRing R P)).height := hA
      _ = (maximalIdeal (Localization.AtPrime P)).height :=
        (originalFullLocalization_maximalIdeal_height R P h3).symm
  · exact Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_maximalIdeal_height
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_ringKrullDim
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_maximalIdeal_spanFinrank_le
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_generator_height_eq
