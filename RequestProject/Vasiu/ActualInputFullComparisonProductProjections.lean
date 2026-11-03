import RequestProject.Vasiu.ActualInputFullComparisonProductMap
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullOriginalProductIso_fst"
theorem inputFullOriginalProductIso_fst (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullOriginalProductIso R i O A I a).hom ≫ pullback.fst _ _ ≫
      inputOriginalToFullGroupMap R i O A I a =
      (inputFullProductCover R i O A I).f a ≫
        pullback.fst (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom := by
  have h := congrArg (fun f => f ≫ pullback.fst (inputFullGroup R i O A I).hom
    (inputFullGroup R i O A I).hom) (inputFullOriginalProductIso_pair R i O A I a)
  simpa only [inputOriginalToFullPairMap, Category.assoc, pullback.map,
    pullback.lift_fst, pullback.lift_fst_assoc] using h

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullOriginalProductIso_snd"
theorem inputFullOriginalProductIso_snd (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullOriginalProductIso R i O A I a).hom ≫ pullback.snd _ _ ≫
      inputOriginalToFullGroupMap R i O A I a =
      (inputFullProductCover R i O A I).f a ≫
        pullback.snd (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom := by
  have h := congrArg (fun f => f ≫ pullback.snd (inputFullGroup R i O A I).hom
    (inputFullGroup R i O A I).hom) (inputFullOriginalProductIso_pair R i O A I a)
  simpa only [inputOriginalToFullPairMap, Category.assoc, pullback.map,
    pullback.lift_snd, pullback.lift_snd_assoc] using h
end VasiuICM.TypedActualInputGlue
