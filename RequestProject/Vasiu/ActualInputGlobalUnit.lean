import RequestProject.Vasiu.ActualInputUnitCompatibility
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)





def inputGlobalUnit : (actualControlledStageOpen R i O (inputStage R i O A I)).toScheme ⟶ inputCarrier R i O A I :=
  ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I)).glueMorphisms
    (inputLocalUnit R i O A I) (inputLocalUnit_overlap R i O A I)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalUnit_patch"
theorem inputGlobalUnit_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a ≫ inputGlobalUnit R i O A I =
      inputLocalUnit R i O A I a :=
  ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I)).ι_glueMorphisms
    (inputLocalUnit R i O A I) (inputLocalUnit_overlap R i O A I) a
end VasiuICM.TypedActualInputGlue
