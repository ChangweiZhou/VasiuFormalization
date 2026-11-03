import RequestProject.Vasiu.ActualInputProductCover
import RequestProject.Reuse.LiteralModelIntersectionPullback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputProductPair (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : Scheme := pullback (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a))
def inputProductPairLeft (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : inputProductPair R i O A I a b ⟶ (inputProductCover R i O A I).X a :=
  literalModelIntersectionLeft (inputRelativeSquareStructure R i O A I) (I.witnesses.schemePairLeftBase I.commonStage a b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
def inputProductPairRight (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : inputProductPair R i O A I a b ⟶ (inputProductCover R i O A I).X b :=
  literalModelIntersectionRight (inputRelativeSquareStructure R i O A I) (I.witnesses.schemePairLeftBase I.commonStage a b) (I.witnesses.schemePairRightBase I.commonStage a b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePair_isPullback (inputStage R i O A I) a b)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPair_isPullback"
theorem inputProductPair_isPullback (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputProductPairLeft R i O A I a b) (inputProductPairRight R i O A I a b)
      ((inputProductCover R i O A I).f a) ((inputProductCover R i O A I).f b) :=
  literalModelIntersection_isPullback (inputRelativeSquareStructure R i O A I) (I.witnesses.schemePairLeftBase I.commonStage a b) (I.witnesses.schemePairRightBase I.commonStage a b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePair_isPullback (inputStage R i O A I) a b)
end VasiuICM.TypedActualInputGlue
