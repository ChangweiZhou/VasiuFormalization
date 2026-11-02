import RequestProject.Vasiu.ActualInputStagePatchLocalCartesian
import RequestProject.Reuse.NativePatchCoverCartesian
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)



run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatch_isPullback"
theorem inputStagePatch_isPullback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputInclusion R i O A I a) (inputPatchStructure R i O A I a)
      (inputStructure R i O A I)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) :=
  nativePatchCoverCartesian (inputGlue R i O A I).openCover a
    (inputPatchStructure R i O A I a) (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (fun b => I.witnesses.schemeNativeOverlap I.commonStage b a)
    (fun b => inputPairRight R i O A I b a) (fun b => inputPairLeft R i O A I b a)
    (fun b => (inputPair_isPullback R i O A I b a).flip)
    (fun b => inputStagePatch_localCartesian R i O A I a b)
end VasiuICM.TypedActualInputGlue
