import RequestProject.Vasiu.ActualInputNativeInclusionGroupReadback
import RequestProject.Vasiu.ActualInputPatchOriginalGroupReadback
import RequestProject.Vasiu.ActualInputPatchFullIsoInverseGroupReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
open TwoPatchGroupReflection
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)


def chosenInputNativeInclusionGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    TwoPatchGroupReflection.Readback (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a)
      (inputGlobalCommGroup R i O A (chosenOriginalControlledInputs R i O A))
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A (chosenOriginalControlledInputs R i O A)) a)
      (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) :=
  inputNativeInclusionGroupReadback R i O A (chosenOriginalControlledInputs R i O A) a

def chosenInputPatchOriginalGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a) (inputPatchFullMap R i O A (chosenOriginalControlledInputs R i O A) a)
      (inputPatchOriginalMap R i O A (chosenOriginalControlledInputs R i O A) a) :=
  inputPatchOriginalGroupReadback R i O A (chosenOriginalControlledInputs R i O A) a

def chosenInputPatchFullIsoInverseGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      ((inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).baseChange (inputPatchFullMap R i O A (chosenOriginalControlledInputs R i O A) a)) (𝟙 _)
      (inputPatchFullIso R i O A (chosenOriginalControlledInputs R i O A) a).inv :=
  inputPatchFullIsoInverseGroupReadback R i O A (chosenOriginalControlledInputs R i O A) a
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenInputNativeInclusionGroupReadback
#print axioms VasiuICM.TypedActualInputGlue.chosenInputPatchOriginalGroupReadback
#print axioms VasiuICM.TypedActualInputGlue.chosenInputPatchFullIsoInverseGroupReadback
