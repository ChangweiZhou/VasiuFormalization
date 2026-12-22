import RequestProject.Vasiu.ActualStageNoetherianPrincipalCover
import RequestProject.Vasiu.OriginalSaturatedExtensibleOpen

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (U : (originalPrescribedDrinfeldLimitScheme R).Opens)

/-- A finite cover of the actual saturated finite-stage open, not of an assumed QC full open. -/
structure OriginalSaturatedPrincipalCover where
  generators : Finset (actualStageRing R i)
  covers : ∀ x : PrimeSpectrum (actualStageRing R i),
    x ∈ originalSaturatedStageOpen R i U ↔
      ∃ f ∈ generators, x ∈ PrimeSpectrum.basicOpen f

/-- Noetherianity is used only on the actual finite stage. -/
theorem originalSaturatedPrincipalCover_nonempty [IsNoetherianRing R] :
    Nonempty (OriginalSaturatedPrincipalCover R i U) := by
  obtain ⟨fs,hfs⟩ := actualStageOpen_finite_principal_cover R i
    (originalSaturatedStageOpen R i U)
  exact ⟨⟨fs,hfs⟩⟩

noncomputable def chosenOriginalSaturatedPrincipalCover [IsNoetherianRing R] :
    OriginalSaturatedPrincipalCover R i U :=
  Classical.choice (originalSaturatedPrincipalCover_nonempty R i U)

namespace OriginalSaturatedPrincipalCover
variable {R i U} (C : OriginalSaturatedPrincipalCover R i U)
abbrev Index := {f // f ∈ C.generators}
def element (a : C.Index) : actualStageRing R i := a.val

theorem basicOpen_subset (a : C.Index) :
    (PrimeSpectrum.basicOpen (C.element a)).carrier ⊆ (originalSaturatedStageOpen R i U).carrier := by
  intro x hx
  exact (C.covers x).mpr ⟨a.val,a.property,hx⟩
end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
