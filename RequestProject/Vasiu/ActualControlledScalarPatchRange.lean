import RequestProject.Vasiu.ActualControlledStageOpen

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {U : (originalPrescribedDrinfeldLimitScheme R).Opens}
local instance ActualControlledScalarPatchRange_tailAlgebra (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i U)

def scalarPatchMap (j : Under i) (a : C.Index) :
    Spec (.of (actualLocalizedStageRing R i (C.element a) j)) ⟶
      Spec (.of (actualStageRing R j.right)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i (C.element a) j)))

theorem scalarPatch_range (j : Under i) (a : C.Index) :
    Set.range (C.scalarPatchMap j a).base =
      (PrimeSpectrum.basicOpen
        (algebraMap (actualStageRing R i) (actualStageRing R j.right) (C.element a))).carrier :=
  PrimeSpectrum.localization_away_comap_range
    (actualLocalizedStageRing R i (C.element a) j)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (C.element a))

theorem scalarPatch_range_subset (j : Under i) (a : C.Index) :
    Set.range (C.scalarPatchMap j a).base ⊆ actualControlledStageOpen R i U j := by
  intro x hx
  apply (C.controlled_mem_iff j x).mpr
  exact ⟨a, (Set.ext_iff.mp (C.scalarPatch_range j a) x).mp hx⟩

/-- The finite selected scalar patches cover exactly the controlled open. -/
theorem controlled_mem_iff_patch_range (j : Under i)
    (x : PrimeSpectrum (actualStageRing R j.right)) :
    x ∈ actualControlledStageOpen R i U j ↔
      ∃ a : C.Index, x ∈ Set.range (C.scalarPatchMap j a).base := by
  rw [C.controlled_mem_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(Set.ext_iff.mp (C.scalarPatch_range j a) x).mpr ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(Set.ext_iff.mp (C.scalarPatch_range j a) x).mp ha⟩
end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
