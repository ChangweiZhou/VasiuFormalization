import RequestProject.Vasiu.OriginalControlledPatchCartesian
import RequestProject.Vasiu.ActualInputComponentData
import RequestProject.Reuse.GenericNativeComponent
import RequestProject.Reuse.GenericSourceComponent
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputNativeComponentIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputNativeComponent R i O A I a ≅
      pullback (inputPatchStructure R i O A I a) (inputPatchFullMap R i O A I a) :=
  nativeCoverComponentIso (inputStructure R i O A I) (inputBeta R i O A I)
    (inputInclusion R i O A I a) (inputPatchStructure R i O A I a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputPatchFullMap R i O A I a)
    (inputStructure_patch_factor R i O A I a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledPatch_isPullback (inputStage R i O A I) a)
def inputOriginalComponentIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalComponent R i O A a ≅
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier :=
  localizedRefinedModelFullIso A.hom (originalControlledFullInclusion R i O)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_original a)
end VasiuICM.TypedActualInputGlue
