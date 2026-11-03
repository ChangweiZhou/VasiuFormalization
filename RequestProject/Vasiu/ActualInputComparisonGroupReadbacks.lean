import RequestProject.Vasiu.ActualInputComparisonGroups
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalToFullGroupReadback"
def inputOriginalToFullGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      (inputFullGroup R i O A I)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
      (inputOriginalToFullGroupMap R i O A I a) :=
  ((inputPatchOriginalGroupReadback R i O A I a).comp (inputNativeInclusionGroupReadback R i O A I a)).targetLiftOfEq
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputBeta R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledPatch_full_square (inputStage R i O A I) a).symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalRestrictionGroupReadback"
def inputOriginalRestrictionGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      (inputOriginalGroup R i O A)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
      (inputOriginalRestrictionGroupMap R i O A a) :=
  SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    (originalControlledFullInclusion R i O)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_original a)
end VasiuICM.TypedActualInputGlue
