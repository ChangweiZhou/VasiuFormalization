import RequestProject.Vasiu.ActualInputLocalGroupData
import RequestProject.Reuse.LocalGroupGround
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalUnit_over"
theorem inputLocalUnit_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalUnit R i O A I a ≫ inputStructure R i O A I =
      (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a :=
  localGroupUnitGround (inputPatchGroup R i O A I a) (inputInclusion R i O A I a)
    (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputStructure_patch_factor R i O A I a)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalGroupInverse_over"
theorem inputLocalGroupInverse_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalGroupInverse R i O A I a ≫ inputStructure R i O A I =
      inputInclusion R i O A I a ≫ inputStructure R i O A I :=
  localGroupInverseGround (inputPatchGroup R i O A I a) (inputInclusion R i O A I a)
    (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputStructure_patch_factor R i O A I a)
end VasiuICM.TypedActualInputGlue
