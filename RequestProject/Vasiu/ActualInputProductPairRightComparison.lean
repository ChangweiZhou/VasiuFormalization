import RequestProject.Vasiu.ActualInputProductPairSquareMaps
import RequestProject.Vasiu.ActualInputProductPairLeft
import RequestProject.Vasiu.ActualInputProductPairRight
import RequestProject.Vasiu.ActualInputProductPatchLeft
import RequestProject.Vasiu.ActualInputProductPatchRight
import RequestProject.Reuse.ProductSquareRestrictionComparison
import RequestProject.Vasiu.ActualInputProductPairSwappedReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairRight_comparison"
theorem inputProductPairRight_comparison (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductPairRight R i O A I a b) ≫ (inputProductPatchIso R i O A I b).hom = (inputProductPairIso R i O A I a b).hom ≫ inputProductPairSquareRight R i O A I a b := by
  letI : Mono (inputInclusion R i O A I b) := inferInstanceAs (Mono ((inputGlue R i O A I).ι b))
  exact productSquareRestrictionComparison (inputNativePairGroup R i O A I a b).hom (inputPatchGroup R i O A I b).hom (inputPairRight R i O A I a b) (I.witnesses.schemePairRightBase I.commonStage a b) (inputPairRightGroupProjection R i O A I a b).over.symm (inputInclusion R i O A I b)
    (inputProductPairRight R i O A I a b) (inputProductPatchIso R i O A I b).hom (inputProductPairIso R i O A I a b).hom ((inputProductCover R i O A I).f b) (pullback.fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a))) (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I)) (pullback.snd (inputStructure R i O A I) (inputStructure R i O A I))
    (LiteralSchemeLift.restriction_fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) b) (I.witnesses.schemePairRightBase I.commonStage a b) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePair_isPullback (inputStage R i O A I) a b).w.symm)
    (inputProductPatchIso_fst_inclusion R i O A I b)
    (inputProductPatchIso_snd_inclusion R i O A I b)
    (inputProductPairIso_fst_right_inclusion R i O A I a b)
    (inputProductPairIso_snd_right_inclusion R i O A I a b)
end VasiuICM.TypedActualInputGlue
