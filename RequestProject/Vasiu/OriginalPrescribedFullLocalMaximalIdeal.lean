import RequestProject.Vasiu.OriginalPrescribedCoefficientLocalProperties
import RequestProject.Vasiu.OriginalPrescribedLocalRepresentatives

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The maximal ideal of the actual original full localization is generated
by its contracted coefficient maximal ideal. Only finite-stage unramifiedness
and actual local representatives are used, not Noetherianity of the limit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalFullLocalization_map_maximalIdeal :
    (maximalIdeal (originalCoefficientLocalRing R P)).map
      (originalCoefficientLocalToFull R P) = maximalIdeal (Localization.AtPrime P) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact map_nonunit (originalCoefficientLocalToFull R P) x hx
  · intro x hx
    obtain ⟨i, hi, a, ha⟩ := originalStageLocal_exists_representative_above R P
      (originalUnitDrinfeldLevelThree R) x
    have hma : a ∈ maximalIdeal (originalStageLocalRing R P i) := by
      intro hu
      exact hx (ha ▸ hu.map (originalStageLocalToFull R P i))
    rw [← originalStageLocal_map_maximalIdeal R P i] at hma
    have hm := Ideal.mem_map_of_mem (originalStageLocalToFull R P i) hma
    rw [Ideal.map_map, originalCoefficientLocalToFull_factor, ha] at hm
    exact hm

theorem originalFullLocalization_maximalIdeal_fg [IsNoetherianRing R]
    (h3 : IsUnit (3 : R)) : (maximalIdeal (Localization.AtPrime P)).FG := by
  letI := originalCoefficientLocal_noetherian R P h3
  rw [← originalFullLocalization_map_maximalIdeal R P]
  exact (maximalIdeal (originalCoefficientLocalRing R P)).fg_of_isNoetherianRing.map _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_map_maximalIdeal
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_maximalIdeal_fg
