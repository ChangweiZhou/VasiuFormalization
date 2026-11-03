import RequestProject.Vasiu.ActualInputProductPairLeft
import RequestProject.Vasiu.ActualInputProductPairRight
import RequestProject.Vasiu.ActualInputNativePairGroupInclusions
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairIso_fst_right_inclusion"
theorem inputProductPairIso_fst_right_inclusion (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductPairIso R i O A I a b).hom ≫ pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ inputPairRight R i O A I a b ≫ inputInclusion R i O A I b =
    pullback.fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) := by
  calc
    _ = (inputProductPairIso R i O A I a b).hom ≫ pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) :=
      congrArg (fun v => (inputProductPairIso R i O A I a b).hom ≫ pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ v)
        (inputNativePairGroup_inclusions R i O A I a b).symm
    _ = _ := inputProductPairIso_fst_inclusion R i O A I a b

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairIso_snd_right_inclusion"
theorem inputProductPairIso_snd_right_inclusion (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductPairIso R i O A I a b).hom ≫ pullback.snd (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ inputPairRight R i O A I a b ≫ inputInclusion R i O A I b =
    pullback.fst (inputRelativeSquareStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ≫ pullback.snd (inputStructure R i O A I) (inputStructure R i O A I) := by
  calc
    _ = (inputProductPairIso R i O A I a b).hom ≫ pullback.snd (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) :=
      congrArg (fun v => (inputProductPairIso R i O A I a b).hom ≫ pullback.snd (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ v)
        (inputNativePairGroup_inclusions R i O A I a b).symm
    _ = _ := inputProductPairIso_snd_inclusion R i O A I a b
end VasiuICM.TypedActualInputGlue
