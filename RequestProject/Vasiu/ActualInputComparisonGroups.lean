import RequestProject.Vasiu.ActualInputGlobalAbelianReadbacks
import RequestProject.Vasiu.ActualInputGlobalComparison
import RequestProject.Vasiu.ActualInputNativeInclusionGroupReadback
import RequestProject.Vasiu.ActualInputPatchOriginalGroupReadback
import RequestProject.Reuse.SameOriginalGroupPatchReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection

def inputFullGroup : CommGroupSchemeOver (originalControlledFullOpen R i O).toScheme :=
  (inputGlobalAbelian R i O A I).toCommGroupSchemeOver.baseChange (inputBeta R i O A I)
def inputOriginalGroup : CommGroupSchemeOver (originalControlledFullOpen R i O).toScheme :=
  (OriginalControlledSource.originalRestriction R i O A).toCommGroupSchemeOver

def inputOriginalToFullGroupMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier ⟶
      (inputFullGroup R i O A I).carrier :=
  Readback.targetLiftOfEqMap
    ((inputPatchOriginalGroupReadback R i O A I a).comp (inputNativeInclusionGroupReadback R i O A I a))
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputBeta R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledPatch_full_square (inputStage R i O A I) a).symm

def inputOriginalRestrictionGroupMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier ⟶
      (inputOriginalGroup R i O A).carrier :=
  SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    (originalControlledFullInclusion R i O)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_original a)
end VasiuICM.TypedActualInputGlue
