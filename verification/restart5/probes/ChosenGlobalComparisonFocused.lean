import RequestProject.Vasiu.ActualInputGlobalComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

def chosenControlledGlobalComparison :
    inputFullModel R i O A (chosenOriginalControlledInputs R i O A) ≅
      (OriginalControlledSource.originalRestriction R i O A).carrier :=
  inputGlobalComparison R i O A (chosenOriginalControlledInputs R i O A)

theorem chosenControlledGlobalComparison_over :
    (chosenControlledGlobalComparison R i O A).hom ≫
      (OriginalControlledSource.originalRestriction R i O A).hom =
    pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A))
      (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) :=
  inputGlobalComparison_over R i O A (chosenOriginalControlledInputs R i O A)

theorem chosenControlledGlobalComparison_inv_over :
    (chosenControlledGlobalComparison R i O A).inv ≫
      pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A))
        (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) =
    (OriginalControlledSource.originalRestriction R i O A).hom :=
  inputGlobalComparison_inv_over R i O A (chosenOriginalControlledInputs R i O A)

theorem chosenControlledGlobalComparison_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫
      (chosenControlledGlobalComparison R i O A).hom =
    inputLocalForward R i O A (chosenOriginalControlledInputs R i O A) a :=
  inputGlobalForward_patch R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenControlledGlobalComparison_inv_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalCover R i O A).f a ≫
      (chosenControlledGlobalComparison R i O A).inv =
    inputLocalInverse R i O A (chosenOriginalControlledInputs R i O A) a :=
  inputGlobalInverse_patch R i O A (chosenOriginalControlledInputs R i O A) a
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenControlledGlobalComparison
#print axioms VasiuICM.TypedActualInputGlue.chosenControlledGlobalComparison_over
#print axioms VasiuICM.TypedActualInputGlue.chosenControlledGlobalComparison_inv_over
#print axioms VasiuICM.TypedActualInputGlue.chosenControlledGlobalComparison_patch
#print axioms VasiuICM.TypedActualInputGlue.chosenControlledGlobalComparison_inv_patch
