import RequestProject.Vasiu.ActualInputComponentIsos
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalComponentIso_original"
theorem inputOriginalComponentIso_original (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalComponentIso R i O A a).hom ≫ pullback.fst A.hom
      ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a) =
      pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≫
        pullback.fst A.hom (originalControlledFullInclusion R i O) :=
  localizedRefinedModelFullIso_hom_fst _ _ _ _ _

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalComponentIso_full"
theorem inputOriginalComponentIso_full (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalComponentIso R i O A a).hom ≫
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom =
      pullback.snd (OriginalControlledSource.originalRestriction R i O A).hom ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) :=
  localizedRefinedModelFullIso_hom_snd _ _ _ _ _

end VasiuICM.TypedActualInputGlue
