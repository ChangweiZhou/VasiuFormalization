import RequestProject.Vasiu.ActualInputProductPairIso
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairIso_fst_inclusion"
theorem inputProductPairIso_fst_inclusion (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductPairIso R i O A I a b).hom ≫ pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) =
      pullback.fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) := by
  calc
    _ = ((inputProductPairIso R i O A I a b).hom ≫ pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom) ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) := (Category.assoc _ _ _).symm
    _ = (relativeProductBaseChangeLeft (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ (inputNativePairStageIso R i O A I a b).inv) ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) :=
      congrArg (fun v => v ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a))
        (originalProductBaseChangeComparison_hom_fst (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) (inputNativePairGroup R i O A I a b).hom
          (inputNativePairStageIso R i O A I a b).symm (inputNativePairStageIso_hom_snd R i O A I a b))
    _ = relativeProductBaseChangeLeft (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ ((inputNativePairStageIso R i O A I a b).inv ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a)) := Category.assoc _ _ _
    _ = relativeProductBaseChangeLeft (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ pullback.fst (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) :=
      congrArg (fun v => relativeProductBaseChangeLeft (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ v) (inputNativePairStageIso_inv_inclusion R i O A I a b)
    _ = _ := pullback.lift_fst _ _ _
end VasiuICM.TypedActualInputGlue
