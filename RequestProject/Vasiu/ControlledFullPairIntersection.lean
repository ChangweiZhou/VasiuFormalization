import RequestProject.Vasiu.OriginalControlledFullPatchLifts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! The literal full product localization is the intersection of the two
canonical patches of Fi. No pair-intersection assumption is supplied. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

theorem controlledFullPair_isPullback (a b : C.Index) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (C.element a) (C.element b))))
      (C.controlledFullPatchMap a) (C.controlledFullPatchMap b) := by
  let H := actualLocalizedFullProduct_isPullback R i (C.element a) (C.element b)
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _
    (originalControlledFullOpen R i O).ι _ _
    (C.controlledFullPatchMap_fac a) (C.controlledFullPatchMap_fac b) H.cone H.isLimit)

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
