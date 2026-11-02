import RequestProject.Vasiu.OriginalControlledPatchCartesian

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O) (j : Under i)

theorem controlledPairStage_isPullback (a b : C.Index) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫
        C.controlledFullPatchMap a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (C.element a*C.element b) j)))
      (originalControlledFullStageMap R i O j)
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (C.element a) (C.element b) j)) ≫
        C.controlledStagePatchMap j a) :=
  (actualLocalizedProductLeft_isPullback R i (C.element a) (C.element b) j).flip.paste_horiz
    (C.controlledPatch_isPullback j a)

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
