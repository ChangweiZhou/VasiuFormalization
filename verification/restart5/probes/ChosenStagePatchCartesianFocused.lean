import RequestProject.Vasiu.ActualInputStagePatchReadbacks
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)





theorem chosenStagePatch_isPullback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a)
      (inputPatchStructure R i O A (chosenOriginalControlledInputs R i O A) a)
      (inputStructure R i O A (chosenOriginalControlledInputs R i O A))
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap
        (inputStage R i O A (chosenOriginalControlledInputs R i O A)) a) :=
  inputStagePatch_isPullback R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenStagePatchIso_hom_fst (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst _ _ = inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a :=
  inputStagePatchIso_hom_fst R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenStagePatchIso_hom_snd (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.snd _ _ = inputPatchStructure R i O A (chosenOriginalControlledInputs R i O A) a :=
  inputStagePatchIso_hom_snd R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenStagePatchIso_inv_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).inv ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a = pullback.fst _ _ :=
  inputStagePatchIso_inv_inclusion R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenStagePatchIso_inv_structure (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputStagePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).inv ≫ inputPatchStructure R i O A (chosenOriginalControlledInputs R i O A) a = pullback.snd _ _ :=
  inputStagePatchIso_inv_structure R i O A (chosenOriginalControlledInputs R i O A) a
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenStagePatch_isPullback
#print axioms VasiuICM.TypedActualInputGlue.chosenStagePatchIso_hom_fst
#print axioms VasiuICM.TypedActualInputGlue.chosenStagePatchIso_hom_snd
#print axioms VasiuICM.TypedActualInputGlue.chosenStagePatchIso_inv_inclusion
#print axioms VasiuICM.TypedActualInputGlue.chosenStagePatchIso_inv_structure
