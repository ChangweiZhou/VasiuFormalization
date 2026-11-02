import RequestProject.Vasiu.OriginalControlledStagePatchLifts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! The literal stage product localization is the intersection of the two
canonical patches of Vj. No pair-intersection assumption is supplied. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O) (j : Under i)

theorem controlledStagePair_isPullback (a b : C.Index) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (C.element a) (C.element b) j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (C.element a) (C.element b) j)))
      (C.controlledStagePatchMap j a) (C.controlledStagePatchMap j b) := by
  let H := actualLocalizedStageProduct_isPullback R i (C.element a) (C.element b) j
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _
    (actualControlledStageOpen R i O j).ι _ _
    (C.controlledStagePatchMap_fac j a) (C.controlledStagePatchMap_fac j b) H.cone H.isLimit)

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
