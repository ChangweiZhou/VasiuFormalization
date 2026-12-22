import RequestProject.Vasiu.OriginalControlledFullPatchLifts
import Mathlib.AlgebraicGeometry.Cover.Open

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
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

theorem controlledFullPatchMap_covers (x : originalControlledFullOpen R i O) :
    ∃ (a : C.Index) (y : Spec (.of (actualLocalizedFullRing R i (C.element a)))),
      C.controlledFullPatchMap a y = x := by
  have hx : (originalControlledFullOpen R i O).ι x ∈ originalControlledFullOpen R i O := x.property
  obtain ⟨a,y,hy⟩ := (C.controlledFull_mem_iff_patch_range
    ((originalControlledFullOpen R i O).ι x)).mp hx
  refine ⟨a,y,?_⟩
  apply (Scheme.Hom.isOpenEmbedding (originalControlledFullOpen R i O).ι).injective
  calc
    (originalControlledFullOpen R i O).ι (C.controlledFullPatchMap a y) = C.fullPatchMap a y :=
      congrArg (fun f => f y) (C.controlledFullPatchMap_fac a)
    _ = _ := hy

/-- The actual finite original localization patches cover precisely Fi. -/
def controlledFullOpenCover : (originalControlledFullOpen R i O).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers C.Index
    (fun a => Spec (.of (actualLocalizedFullRing R i (C.element a))))
    C.controlledFullPatchMap C.controlledFullPatchMap_covers C.controlledFullPatchMap_open

end OriginalSaturatedPrincipalCover

/-- The terminal cover is genuinely chosen from the finite-stage Noetherian theorem. -/
def chosenOriginalControlledFullOpenCover
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (O : (originalPrescribedDrinfeldLimitScheme R).Opens) :
    (originalControlledFullOpen R i O).toScheme.OpenCover :=
  (chosenOriginalSaturatedPrincipalCover R i O).controlledFullOpenCover

end VasiuICM.StandardModularUniversalProjectiveCurve
