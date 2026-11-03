import RequestProject.Vasiu.ActualInputGlobalMultiplicationGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenGlobalMultiplicationReadbacks :
  (inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) ≫ (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) = pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) ∧
  (∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
    (inputProductCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) =
      (inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).mul ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) :=
  ⟨inputGlobalMultiplication_over R i O A (chosenOriginalControlledInputs R i O A), fun a => inputGlobalMultiplication_patch R i O A (chosenOriginalControlledInputs R i O A) a⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalMultiplicationReadbacks
