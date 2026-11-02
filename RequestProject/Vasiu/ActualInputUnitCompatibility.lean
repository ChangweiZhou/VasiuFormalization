import RequestProject.Vasiu.ActualInputPairLeftGroupProjection
import RequestProject.Vasiu.ActualInputPairRightGroupProjection
import RequestProject.Reuse.GroupReadbackGluingCompatibility
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalUnit_pair"
theorem inputLocalUnit_pair (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    I.witnesses.schemePairLeftBase I.commonStage a b ≫ inputLocalUnit R i O A I a =
      I.witnesses.schemePairRightBase I.commonStage a b ≫ inputLocalUnit R i O A I b :=
  readbackUnitCompatibility (inputPairLeftGroupProjection R i O A I a b)
    (inputPairRightGroupProjection R i O A I a b) (inputInclusion R i O A I a)
    (inputInclusion R i O A I b) (inputPair_isPullback R i O A I a b).w

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalUnit_overlap"
theorem inputLocalUnit_overlap (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback.fst
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) b) ≫ inputLocalUnit R i O A I a =
    pullback.snd
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) b) ≫ inputLocalUnit R i O A I b :=
  pullbackCompatibility_of_isPullback ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePair_isPullback (inputStage R i O A I) a b)
    (inputLocalUnit R i O A I a) (inputLocalUnit R i O A I b)
    (inputLocalUnit_pair R i O A I a b)
end VasiuICM.TypedActualInputGlue
