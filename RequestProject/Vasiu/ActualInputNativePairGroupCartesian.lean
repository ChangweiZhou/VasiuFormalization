import RequestProject.Vasiu.ActualInputProductCover
import RequestProject.Vasiu.OriginalProductBaseChangeComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputNativePairGroup (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  (inputPatchGroup R i O A I a).baseChange (I.witnesses.schemePairLeftBase I.commonStage a b)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativePairGroup_isPullback"
theorem inputNativePairGroup_isPullback (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a)
      (inputNativePairGroup R i O A I a b).hom (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) :=
  (IsPullback.of_hasPullback (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)).paste_horiz
    (inputStagePatch_isPullback R i O A I a)
end VasiuICM.TypedActualInputGlue
