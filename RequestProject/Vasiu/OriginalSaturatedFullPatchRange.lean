import RequestProject.Vasiu.OriginalSaturatedPrincipalCover
import RequestProject.Vasiu.ActualLocalizedProductLegs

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
local instance OriginalSaturatedFullPatchRange_fullAlgebra :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

/-- Literal principal inclusion into the original full scheme. -/
def fullPatchMap (a : C.Index) :
    Spec (.of (actualLocalizedFullRing R i (C.element a))) ⟶
      originalPrescribedDrinfeldLimitScheme R :=
  Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedFullRing R i (C.element a))))

/-- Saturation places every selected full scalar patch inside the original open. -/
theorem fullPatch_range_subset (a : C.Index) :
    Set.range (C.fullPatchMap a).base ⊆ O := by
  rintro y ⟨x,rfl⟩
  have hx : PrimeSpectrum.comap
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedFullRing R i (C.element a))) x ∈
      PrimeSpectrum.basicOpen
        (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (C.element a)) := by
    exact (Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range
      (actualLocalizedFullRing R i (C.element a))
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (C.element a))) _).mp ⟨x,rfl⟩
  have hi : (originalPrescribedDrinfeldLimitProjection R i).base
      ((C.fullPatchMap a).base x) ∈ PrimeSpectrum.basicOpen (C.element a) := hx
  exact integralSaturatedOpen_preimage_subset
    (originalPrescribedLevelToLimitRing R i) (originalLevelToLimitRing_integral R i) O
    (C.basicOpen_subset a hi)

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
