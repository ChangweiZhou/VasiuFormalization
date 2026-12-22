import RequestProject.Vasiu.OriginalControlledStagePatchLifts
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
variable (C : OriginalSaturatedPrincipalCover R i O) (j : Under i)

theorem controlledStagePatchMap_open (a : C.Index) :
    IsOpenImmersion (C.controlledStagePatchMap j a) := by
  letI : IsOpenImmersion (C.scalarPatchMap j a) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (C.element a) j))))
    infer_instance
  letI : IsOpenImmersion (C.controlledStagePatchMap j a ≫ (actualControlledStageOpen R i O j).ι) := by
    rw [C.controlledStagePatchMap_fac]
    infer_instance
  exact IsOpenImmersion.of_comp (C.controlledStagePatchMap j a) (actualControlledStageOpen R i O j).ι

theorem controlledStagePatchMap_covers (x : (actualControlledStageOpen R i O j).toScheme) :
    ∃ (a : C.Index) (y : Spec (.of (actualLocalizedStageRing R i (C.element a) j))),
      C.controlledStagePatchMap j a y = x := by
  have hx : (actualControlledStageOpen R i O j).ι x ∈ actualControlledStageOpen R i O j := x.property
  obtain ⟨a,y,hy⟩ := (C.controlled_mem_iff_patch_range j
    ((actualControlledStageOpen R i O j).ι x)).mp hx
  refine ⟨a,y,?_⟩
  apply (Scheme.Hom.isOpenEmbedding (actualControlledStageOpen R i O j).ι).injective
  calc
    (actualControlledStageOpen R i O j).ι (C.controlledStagePatchMap j a y) = C.scalarPatchMap j a y :=
      congrArg (fun f => f y) (C.controlledStagePatchMap_fac j a)
    _ = _ := hy

/-- The actual finite stage principal localizations jointly cover precisely Vj. -/
def controlledStageOpenCover : (actualControlledStageOpen R i O j).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers C.Index
    (fun a => Spec (.of (actualLocalizedStageRing R i (C.element a) j)))
    (C.controlledStagePatchMap j) (C.controlledStagePatchMap_covers j)
    (C.controlledStagePatchMap_open j)

end OriginalSaturatedPrincipalCover

/-- No arbitrary cover is assumed: use the genuinely chosen finite saturated cover. -/
def chosenOriginalControlledStageOpenCover
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (j : Under i) : (actualControlledStageOpen R i O j).toScheme.OpenCover :=
  (chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover j

end VasiuICM.StandardModularUniversalProjectiveCurve
