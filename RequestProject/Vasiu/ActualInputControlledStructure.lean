import RequestProject.Vasiu.ActualInputGlueDataView
import RequestProject.Vasiu.ActualControlledNativeStructure
import RequestProject.Vasiu.ActualControlledPatchFactor
import RequestProject.Vasiu.OriginalControlledFullStageMap
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputStage : Under i := I.commonStage.stage

def inputStructure : inputCarrier R i O A I ⟶ actualControlledStageOpen R i O (inputStage R i O A I) :=
  I.witnesses.schemeControlledNativeStructure (chosenOriginalSaturatedPrincipalCover R i O) I.commonStage

def inputBeta : (originalControlledFullOpen R i O).toScheme ⟶
    actualControlledStageOpen R i O (inputStage R i O A I) :=
  originalControlledFullStageMap R i O (inputStage R i O A I)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStructure_patch_factor"
theorem inputStructure_patch_factor (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputInclusion R i O A I a ≫ inputStructure R i O A I =
      pullback.snd (I.models a).model.hom (I.witnesses.schemePatchBaseMap I.commonStage a) ≫
        (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a :=
  (I.witnesses.schemeControlledNativeStructure_patch (chosenOriginalSaturatedPrincipalCover R i O) I.commonStage a).trans
    (I.witnesses.schemeControlledNativePatchMap_factor (chosenOriginalSaturatedPrincipalCover R i O) I.commonStage a)
end VasiuICM.TypedActualInputGlue
