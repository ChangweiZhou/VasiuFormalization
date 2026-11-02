import RequestProject.Vasiu.ActualInputComponentLeftSquare
import RequestProject.Vasiu.ActualInputComponentRightSquare
import RequestProject.Reuse.GenericOverlapCompatibility
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputInverse_overlap_compatibility"
theorem inputInverse_overlap_compatibility (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback.fst (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)) ≫ inputLocalInverse R i O A I a =
      pullback.snd (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)) ≫ inputLocalInverse R i O A I b :=
  overlap_inverse_compatibility
    (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I)) (inputInclusion R i O A I a)) (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I)) (inputInclusion R i O A I b)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)) (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b))
    (inputLocalComparison R i O A I a) (inputLocalComparison R i O A I b)
    (inputTheta R i O A I a b) (OriginalControlledSource.psi R i O A a b)
    (inputComponent_left_square R i O A I a b)
    (inputComponent_right_square R i O A I a b)
end VasiuICM.TypedActualInputGlue
