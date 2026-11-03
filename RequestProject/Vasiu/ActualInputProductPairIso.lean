import RequestProject.Vasiu.ActualInputProductPairCartesian
import RequestProject.Vasiu.ActualInputNativePairGroupCartesian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputNativePairStageIso (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : (inputNativePairGroup R i O A I a b).carrier ≅ pullback (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) := (inputNativePairGroup_isPullback R i O A I a b).isoPullback
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativePairStageIso_hom_snd"
theorem inputNativePairStageIso_hom_snd (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputNativePairStageIso R i O A I a b).hom ≫ pullback.snd (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) = (inputNativePairGroup R i O A I a b).hom :=
  (inputNativePairGroup_isPullback R i O A I a b).isoPullback_hom_snd
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativePairStageIso_inv_inclusion"
theorem inputNativePairStageIso_inv_inclusion (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputNativePairStageIso R i O A I a b).inv ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a) = pullback.fst (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) :=
  (inputNativePairGroup_isPullback R i O A I a b).isoPullback_inv_fst
def inputProductPairIso (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPair R i O A I a b ≅ pullback (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom :=
  originalProductBaseChangeComparison (inputStructure R i O A I) ((I.witnesses.schemePairLeftBase I.commonStage a b) ≫ ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) (inputNativePairGroup R i O A I a b).hom
    (inputNativePairStageIso R i O A I a b).symm (inputNativePairStageIso_hom_snd R i O A I a b)
end VasiuICM.TypedActualInputGlue
