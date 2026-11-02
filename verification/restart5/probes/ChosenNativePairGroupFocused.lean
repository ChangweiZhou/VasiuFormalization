import RequestProject.Vasiu.ActualFiniteSchemeNativePairOperations
import RequestProject.Vasiu.OriginalChosenControlledInputs
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)




open TwoPatchGroupReflection
def chosenNativePairGroupReadback (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (((((chosenOriginalControlledInputs R i O A).models a).model.toCommGroupSchemeOver).baseChange ((chosenOriginalControlledInputs R i O A).witnesses.schemePatchBaseMap (chosenOriginalControlledInputs R i O A).commonStage a)).baseChange ((chosenOriginalControlledInputs R i O A).witnesses.schemePairLeftBase (chosenOriginalControlledInputs R i O A).commonStage a b)) (((((chosenOriginalControlledInputs R i O A).models b).model.toCommGroupSchemeOver).baseChange ((chosenOriginalControlledInputs R i O A).witnesses.schemePatchBaseMap (chosenOriginalControlledInputs R i O A).commonStage b)).baseChange ((chosenOriginalControlledInputs R i O A).witnesses.schemePairLeftBase (chosenOriginalControlledInputs R i O A).commonStage b a)) (actualLocalizedStageSwapSpecIso R i ((chosenOriginalSaturatedPrincipalCover R i O).element b) ((chosenOriginalSaturatedPrincipalCover R i O).element a) (chosenOriginalControlledInputs R i O A).commonStage.stage).hom ((chosenOriginalControlledInputs R i O A).witnesses.schemeNativePairIso (chosenOriginalControlledInputs R i O A).commonStage a b).hom :=
  (chosenOriginalControlledInputs R i O A).witnesses.schemeNativePairGroupReadback
    (chosenOriginalControlledInputs R i O A).commonStage a b

end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenNativePairGroupReadback
