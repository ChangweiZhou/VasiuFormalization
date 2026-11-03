import RequestProject.Vasiu.ActualInputGlobalCommGroupReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

def chosenGlobalCommGroup : CommGroupSchemeOver (actualControlledStageOpen R i O (inputStage R i O A (chosenOriginalControlledInputs R i O A))).toScheme :=
  inputGlobalCommGroup R i O A (chosenOriginalControlledInputs R i O A)
theorem chosenGlobalCommGroup_exact :
    (chosenGlobalCommGroup R i O A).carrier = inputCarrier R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalCommGroup R i O A).hom = inputStructure R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalCommGroup R i O A).one = inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalCommGroup R i O A).inv = inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalCommGroup R i O A).mul = inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalCommGroup
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalCommGroup_exact
