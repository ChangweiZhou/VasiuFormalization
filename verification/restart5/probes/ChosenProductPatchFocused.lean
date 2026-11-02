import RequestProject.Vasiu.ActualInputProductPatchLeft
import RequestProject.Vasiu.ActualInputProductPatchRight
import RequestProject.Vasiu.ActualInputProductPatchStructure
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenProductPatchReadbacks (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    ((inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputProductCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) ∧
    ((inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.snd (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputProductCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) ∧
    ((inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom =
      pullback.snd (inputRelativeSquareStructure R i O A (chosenOriginalControlledInputs R i O A)) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A (chosenOriginalControlledInputs R i O A)) a)) :=
  ⟨inputProductPatchIso_fst_inclusion R i O A _ a, inputProductPatchIso_snd_inclusion R i O A _ a, inputProductPatchIso_structure R i O A _ a⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenProductPatchReadbacks
