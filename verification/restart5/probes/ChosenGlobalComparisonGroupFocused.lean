import RequestProject.Vasiu.ActualInputGlobalComparisonGroupReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)


def chosenGlobalComparisonGroupReadback :
    TwoPatchGroupReflection.Readback
      (inputFullGroup R i O A (chosenOriginalControlledInputs R i O A))
      (inputOriginalGroup R i O A) (𝟙 _)
      (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom :=
  inputGlobalComparisonGroupReadback R i O A (chosenOriginalControlledInputs R i O A)
theorem chosenGlobalComparison_mul :
    (inputFullGroup R i O A (chosenOriginalControlledInputs R i O A)).mul ≫
      (inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)).hom =
      inputGlobalComparisonPairMap R i O A (chosenOriginalControlledInputs R i O A) ≫
        (inputOriginalGroup R i O A).mul :=
  inputGlobalComparison_mul R i O A (chosenOriginalControlledInputs R i O A)
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalComparisonGroupReadback
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalComparison_mul
