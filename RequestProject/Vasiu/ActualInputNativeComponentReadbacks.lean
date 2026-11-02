import RequestProject.Vasiu.ActualInputComponentIsos
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativeComponentIso_patch"
theorem inputNativeComponentIso_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeComponentIso R i O A I a).hom ≫ pullback.fst _ _ =
      pullback.snd (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) :=
  nativeCoverComponentIso_fst _ _ _ _ _ _ _ _ _

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativeComponentIso_full"
theorem inputNativeComponentIso_full (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeComponentIso R i O A I a).hom ≫ pullback.snd _ _ ≫
      (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a =
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) :=
  nativeCoverComponentIso_snd_ka _ _ _ _ _ _ _ _ _

end VasiuICM.TypedActualInputGlue
