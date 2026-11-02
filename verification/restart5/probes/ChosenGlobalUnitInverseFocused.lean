import RequestProject.Vasiu.ActualInputGlobalUnitGround
import RequestProject.Vasiu.ActualInputGlobalGroupInverseGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenGlobalUnitInverseReadbacks :
    inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A) ≫
      inputStructure R i O A (chosenOriginalControlledInputs R i O A) = 𝟙 _ ∧
    inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A) ≫
      inputStructure R i O A (chosenOriginalControlledInputs R i O A) =
      inputStructure R i O A (chosenOriginalControlledInputs R i O A) ∧
    ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
      (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap
          (inputStage R i O A (chosenOriginalControlledInputs R i O A)) a ≫
          inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A) =
        inputLocalUnit R i O A (chosenOriginalControlledInputs R i O A) a ∧
      inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a ≫
          inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A) =
        inputLocalGroupInverse R i O A (chosenOriginalControlledInputs R i O A) a :=
  ⟨inputGlobalUnit_over R i O A _, inputGlobalGroupInverse_over R i O A _,
    fun a => ⟨inputGlobalUnit_patch R i O A _ a, inputGlobalGroupInverse_patch R i O A _ a⟩⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalUnitInverseReadbacks
