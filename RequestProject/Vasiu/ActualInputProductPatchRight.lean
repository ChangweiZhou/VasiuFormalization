import RequestProject.Vasiu.ActualInputProductPatchIso
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPatchIso_snd_inclusion"
theorem inputProductPatchIso_snd_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductPatchIso R i O A I a).hom ≫ pullback.snd (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom ≫ inputInclusion R i O A I a =
      (inputProductCover R i O A I).f a ≫ pullback.snd (inputStructure R i O A I) (inputStructure R i O A I) := by
  calc
    _ = ((inputProductPatchIso R i O A I a).hom ≫ pullback.snd (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom) ≫ inputInclusion R i O A I a := (Category.assoc _ _ _).symm
    _ = (relativeProductBaseChangeRight (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ≫ (inputStagePatchIso R i O A I a).inv) ≫ inputInclusion R i O A I a :=
      congrArg (fun f => f ≫ inputInclusion R i O A I a)
        (originalProductBaseChangeComparison_hom_snd (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) (inputPatchGroup R i O A I a).hom (inputStagePatchIso R i O A I a).symm (inputStagePatchIso_hom_snd R i O A I a))
    _ = relativeProductBaseChangeRight (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ≫ ((inputStagePatchIso R i O A I a).inv ≫ inputInclusion R i O A I a) := Category.assoc _ _ _
    _ = relativeProductBaseChangeRight (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ≫ pullback.fst (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) :=
      congrArg (fun f => relativeProductBaseChangeRight (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) ≫ f) (inputStagePatchIso_inv_inclusion R i O A I a)
    _ = _ := pullback.lift_fst _ _ _
end VasiuICM.TypedActualInputGlue
