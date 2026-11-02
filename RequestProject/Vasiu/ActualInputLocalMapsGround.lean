import RequestProject.Vasiu.ActualInputLocalComparisonGround
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalForward_over"
theorem inputLocalForward_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalForward R i O A I a ≫ (OriginalControlledSource.originalRestriction R i O A).hom =
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) :=
  (Category.assoc _ _ _).trans (inputLocalComparison_over R i O A I a)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalInverse_over"
theorem inputLocalInverse_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalInverse R i O A I a ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) =
      pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≫
        (OriginalControlledSource.originalRestriction R i O A).hom :=
  (Category.assoc _ _ _).trans
    (((inputLocalComparison R i O A I a).inv_comp_eq).mpr (inputLocalComparison_over R i O A I a).symm)
end VasiuICM.TypedActualInputGlue
