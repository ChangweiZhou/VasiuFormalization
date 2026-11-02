import RequestProject.Vasiu.ActualInputPatchComparisonData
import RequestProject.Vasiu.OriginalControlledSourceIntersection
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputFullModel : Scheme := pullback (inputStructure R i O A I) (inputBeta R i O A I)
def inputNativeComponent (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) : Scheme :=
  pullback (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I)) (inputInclusion R i O A I a)
def inputOriginalComponent (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) : Scheme :=
  pullback (OriginalControlledSource.originalRestriction R i O A).hom
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
end VasiuICM.TypedActualInputGlue
