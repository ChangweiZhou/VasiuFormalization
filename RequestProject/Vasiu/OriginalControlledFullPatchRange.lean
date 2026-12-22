import RequestProject.Vasiu.OriginalControlledFullOpen

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
local instance OriginalControlledFullPatchRange_fullAlgebra :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

theorem fullPatch_range_subset_controlled (a : C.Index) :
    Set.range (C.fullPatchMap a).base ⊆ originalControlledFullOpen R i O := by
  rintro y ⟨x,rfl⟩
  have hx : PrimeSpectrum.comap
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedFullRing R i (C.element a))) x ∈
      PrimeSpectrum.basicOpen
        (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (C.element a)) :=
    (Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range
      (actualLocalizedFullRing R i (C.element a))
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (C.element a))) _).mp ⟨x,rfl⟩
  have hi : (originalPrescribedDrinfeldLimitProjection R i).base
      ((C.fullPatchMap a).base x) ∈ PrimeSpectrum.basicOpen (C.element a) := hx
  exact C.basicOpen_subset a hi

/-- Exact covering statement on Fi, not on the whole full scheme or all of O. -/
theorem controlledFull_mem_iff_patch_range (x : originalPrescribedDrinfeldLimitScheme R) :
    x ∈ originalControlledFullOpen R i O ↔ ∃ a : C.Index, x ∈ Set.range (C.fullPatchMap a).base := by
  constructor
  · intro hx
    obtain ⟨f,hf,hfX⟩ := (C.covers ((originalPrescribedDrinfeldLimitProjection R i).base x)).mp hx
    let a : C.Index := ⟨f,hf⟩
    refine ⟨a,?_⟩
    exact (Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range
      (actualLocalizedFullRing R i (C.element a))
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (C.element a))) x).mpr hfX
  · rintro ⟨a,ha⟩
    exact C.fullPatch_range_subset_controlled a ha

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
