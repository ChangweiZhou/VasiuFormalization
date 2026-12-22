import RequestProject.Vasiu.OriginalControlledFullStageMap
import RequestProject.Vasiu.ActualControlledScalarPatchRange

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

def controlledStagePatchMap (a : C.Index) :
    Spec (.of (actualLocalizedStageRing R i (C.element a) j)) ⟶
      actualControlledStageOpen R i O j :=
  IsOpenImmersion.lift (actualControlledStageOpen R i O j).ι (C.scalarPatchMap j a)
    (by simpa only [Scheme.Opens.range_ι] using! C.scalarPatch_range_subset j a)

theorem controlledStagePatchMap_fac (a : C.Index) :
    C.controlledStagePatchMap j a ≫ (actualControlledStageOpen R i O j).ι = C.scalarPatchMap j a :=
  IsOpenImmersion.lift_fac _ _ _

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalSaturatedPrincipalCover.controlledStagePatchMap_fac
