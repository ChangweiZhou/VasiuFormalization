import RequestProject.Vasiu.ActualInputProductPairSquareMaps
import RequestProject.Vasiu.ActualInputProductPairLeft
import RequestProject.Vasiu.ActualInputProductPairRight
import RequestProject.Vasiu.ActualInputProductPatchLeft
import RequestProject.Vasiu.ActualInputProductPatchRight
import RequestProject.Reuse.ProductSquareRestrictionComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairLeft_comparison"
theorem inputProductPairLeft_comparison (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductPairLeft R i O A I a b) ≫ (inputProductPatchIso R i O A I a).hom = (inputProductPairIso R i O A I a b).hom ≫ inputProductPairSquareLeft R i O A I a b := by
  letI : Mono (inputInclusion R i O A I a) := inferInstanceAs (Mono ((inputGlue R i O A I).ι a))
  exact productSquareRestrictionComparison (inputNativePairGroup R i O A I a b).hom (inputPatchGroup R i O A I a).hom (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)) (I.witnesses.schemePairLeftBase I.commonStage a b) (TwoPatchGroupReflection.Readback.projection (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b)).over.symm (inputInclusion R i O A I a)
    (inputProductPairLeft R i O A I a b) (inputProductPatchIso R i O A I a).hom (inputProductPairIso R i O A I a b).hom ((inputProductCover R i O A I).f a) (pullback.fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a))) (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I)) (pullback.snd (inputStructure R i O A I) (inputStructure R i O A I))
    (LiteralSchemeLift.restriction_fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) (I.witnesses.schemePairLeftBase I.commonStage a b) rfl)
    (inputProductPatchIso_fst_inclusion R i O A I a)
    (inputProductPatchIso_snd_inclusion R i O A I a)
    (inputProductPairIso_fst_inclusion R i O A I a b)
    (inputProductPairIso_snd_inclusion R i O A I a b)
end VasiuICM.TypedActualInputGlue
