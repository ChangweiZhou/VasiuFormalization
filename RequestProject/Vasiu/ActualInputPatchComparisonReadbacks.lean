import RequestProject.Vasiu.ActualInputPatchComparisonData
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchFullIso_over"
theorem inputPatchFullIso_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputPatchFullIso R i O A I a).inv ≫ pullback.snd _ _ =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom :=
  I.witnesses.schemePatchFullIso_over I.commonStage a

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchOriginalMap_original"
theorem inputPatchOriginalMap_original (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPatchOriginalMap R i O A I a ≫
      pullback.fst (I.models a).model.hom (I.witnesses.schemePatchBaseMap I.commonStage a) =
      (I.models a).originalMap :=
  I.witnesses.schemePatchOriginalMap_original I.commonStage a

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchOriginalMap_ground"
theorem inputPatchOriginalMap_ground (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPatchOriginalMap R i O A I a ≫ inputPatchStructure R i O A I a =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ≫
        inputPatchFullMap R i O A I a :=
  I.witnesses.schemePatchOriginalMap_ground I.commonStage a

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchOriginalMap_eq"
theorem inputPatchOriginalMap_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPatchOriginalMap R i O A I a = (inputPatchFullIso R i O A I a).inv ≫ pullback.fst _ _ := rfl
end VasiuICM.TypedActualInputGlue
