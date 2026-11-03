import RequestProject.Vasiu.ActualInputGlobalComparisonUnit
import RequestProject.Vasiu.ActualInputGlobalComparisonInverse
import RequestProject.Vasiu.ActualInputGlobalComparisonGroupGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)


theorem chosenGlobalComparison_unit_inverse :
    (inputFullGroup R i O A (chosenOriginalControlledInputs R i O A)).one ≫
      (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom =
      (inputOriginalGroup R i O A).one ∧
    (inputFullGroup R i O A (chosenOriginalControlledInputs R i O A)).inv ≫
      (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom =
      (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom ≫
        (inputOriginalGroup R i O A).inv ∧
    (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom ≫
      (inputOriginalGroup R i O A).hom =
      (inputFullGroup R i O A (chosenOriginalControlledInputs R i O A)).hom :=
  ⟨inputGlobalComparison_one R i O A (chosenOriginalControlledInputs R i O A),
    inputGlobalComparison_inv R i O A (chosenOriginalControlledInputs R i O A),
    inputGlobalComparison_group_over R i O A (chosenOriginalControlledInputs R i O A)⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalComparison_unit_inverse
