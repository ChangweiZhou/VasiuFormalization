import RequestProject.Vasiu.ActualInputTriplePatchIso
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputTriplePatchIso_second_inclusion"
theorem inputTriplePatchIso_second_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTriplePatchIso R i O A I a).hom ≫ pullback.fst (pullback.fst (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom ≫ (inputPatchGroup R i O A I a).hom) (inputPatchGroup R i O A I a).hom ≫ pullback.snd (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom ≫ inputInclusion R i O A I a =
      (inputTripleCover R i O A I).f a ≫ pullback.fst (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) ≫ (inputStructure R i O A I)) (inputStructure R i O A I) ≫ pullback.snd (inputStructure R i O A I) (inputStructure R i O A I) := by
  have h := congrArg (fun f => f ≫ pullback.fst (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) ≫ (inputStructure R i O A I)) (inputStructure R i O A I) ≫ pullback.snd (inputStructure R i O A I) (inputStructure R i O A I)) (inputCanonicalTripleMap_comparison R i O A I a)
  simpa only [inputCanonicalTripleMap, operationTripleMap, pullback.map,
    Category.assoc, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc] using h
end VasiuICM.TypedActualInputGlue
