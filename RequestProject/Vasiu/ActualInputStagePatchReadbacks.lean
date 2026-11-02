import RequestProject.Vasiu.ActualInputStagePatchCartesian
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)




def inputStagePatchIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    I.witnesses.schemeNativePatch I.commonStage a ≅
      pullback (inputStructure R i O A I)
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) :=
  (inputStagePatch_isPullback R i O A I a).isoPullback

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatchIso_hom_fst"
theorem inputStagePatchIso_hom_fst (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A I a).hom ≫ pullback.fst _ _ = inputInclusion R i O A I a :=
  (inputStagePatch_isPullback R i O A I a).isoPullback_hom_fst

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatchIso_hom_snd"
theorem inputStagePatchIso_hom_snd (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A I a).hom ≫ pullback.snd _ _ = inputPatchStructure R i O A I a :=
  (inputStagePatch_isPullback R i O A I a).isoPullback_hom_snd

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatchIso_inv_inclusion"
theorem inputStagePatchIso_inv_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A I a).inv ≫ inputInclusion R i O A I a = pullback.fst _ _ :=
  (inputStagePatch_isPullback R i O A I a).isoPullback_inv_fst

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatchIso_inv_structure"
theorem inputStagePatchIso_inv_structure (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A I a).inv ≫ inputPatchStructure R i O A I a = pullback.snd _ _ :=
  (inputStagePatch_isPullback R i O A I a).isoPullback_inv_snd
end VasiuICM.TypedActualInputGlue
