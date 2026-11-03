import RequestProject.Vasiu.ActualInputGlobalLeftInverseLaw
import RequestProject.Vasiu.ActualInputGlobalRightInverseLaw
import RequestProject.Vasiu.ActualInputGlobalCommutativity
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenGlobalInverseCommutativityLaws :
    (invLeftLift (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalGroupInverse_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) = (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A))) ∧
    (invRightLift (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalGroupInverse_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) = (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A))) ∧
    ((pullbackSymmetry (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A))).hom ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) = inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A)) :=
  ⟨inputGlobalLeftInverseLaw R i O A (chosenOriginalControlledInputs R i O A), inputGlobalRightInverseLaw R i O A (chosenOriginalControlledInputs R i O A), inputGlobalCommutativity R i O A (chosenOriginalControlledInputs R i O A)⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalInverseCommutativityLaws
