import RequestProject.Vasiu.ActualInputGlobalAbelianReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

def chosenGlobalAbelian : AbelianSchemeCore (actualControlledStageOpen R i O (inputStage R i O A (chosenOriginalControlledInputs R i O A))).toScheme :=
  inputGlobalAbelian R i O A (chosenOriginalControlledInputs R i O A)
theorem chosenGlobalAbelian_exact :
    (chosenGlobalAbelian R i O A).toCommGroupSchemeOver = inputGlobalCommGroup R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalAbelian R i O A).carrier = inputCarrier R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalAbelian R i O A).hom = inputStructure R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalAbelian R i O A).one = inputGlobalUnit R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalAbelian R i O A).inv = inputGlobalGroupInverse R i O A (chosenOriginalControlledInputs R i O A) ∧
    (chosenGlobalAbelian R i O A).mul = inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalAbelian
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalAbelian_exact
