import RequestProject.Vasiu.ActualInputGlobalLeftUnitLaw
import RequestProject.Vasiu.ActualInputGlobalRightUnitLaw
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenGlobalUnitLaws :
    (oneSectionLift (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalUnit_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) = 𝟙 (inputCarrier R i O A (chosenOriginalControlledInputs R i O A))) ∧
    (sectionOneLift (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalUnit_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) = 𝟙 (inputCarrier R i O A (chosenOriginalControlledInputs R i O A))) :=
  ⟨inputGlobalLeftUnit R i O A (chosenOriginalControlledInputs R i O A), inputGlobalRightUnit R i O A (chosenOriginalControlledInputs R i O A)⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalUnitLaws
