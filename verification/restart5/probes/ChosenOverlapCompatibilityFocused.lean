import RequestProject.Vasiu.ActualInputComponentLeftSquare
import RequestProject.Vasiu.ActualInputComponentRightSquare
import RequestProject.Vasiu.ActualInputForwardOverlapCompatibility
import RequestProject.Vasiu.ActualInputInverseOverlapCompatibility
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenComponent_left_square (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A (chosenOriginalControlledInputs R i O A) a b).hom ≫ pullback.fst _ _ ≫
      (inputLocalComparison R i O A (chosenOriginalControlledInputs R i O A) a).hom =
    (OriginalControlledSource.psi R i O A a b).hom ≫ pullback.fst _ _ :=
  inputComponent_left_square R i O A (chosenOriginalControlledInputs R i O A) a b

theorem chosenComponent_right_square (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A (chosenOriginalControlledInputs R i O A) a b).hom ≫ pullback.snd _ _ ≫
      (inputLocalComparison R i O A (chosenOriginalControlledInputs R i O A) b).hom =
    (OriginalControlledSource.psi R i O A a b).hom ≫ pullback.snd _ _ :=
  inputComponent_right_square R i O A (chosenOriginalControlledInputs R i O A) a b

theorem chosenForward_overlap_compatibility (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback.fst (pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A))) (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a)) (pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A))) (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) b)) ≫ inputLocalForward R i O A (chosenOriginalControlledInputs R i O A) a =
      pullback.snd (pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A))) (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a)) (pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A))) (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) b)) ≫ inputLocalForward R i O A (chosenOriginalControlledInputs R i O A) b :=
  inputForward_overlap_compatibility R i O A (chosenOriginalControlledInputs R i O A) a b

theorem chosenInverse_overlap_compatibility (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback.fst (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)) ≫ inputLocalInverse R i O A (chosenOriginalControlledInputs R i O A) a =
      pullback.snd (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)) ≫ inputLocalInverse R i O A (chosenOriginalControlledInputs R i O A) b :=
  inputInverse_overlap_compatibility R i O A (chosenOriginalControlledInputs R i O A) a b
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenComponent_left_square
#print axioms VasiuICM.TypedActualInputGlue.chosenComponent_right_square
#print axioms VasiuICM.TypedActualInputGlue.chosenForward_overlap_compatibility
#print axioms VasiuICM.TypedActualInputGlue.chosenInverse_overlap_compatibility
