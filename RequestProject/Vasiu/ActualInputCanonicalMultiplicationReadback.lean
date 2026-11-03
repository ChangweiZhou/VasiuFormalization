import RequestProject.Vasiu.ActualInputCanonicalPairMap
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputCanonicalPairMap_mul"
theorem inputCanonicalPairMap_mul (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputCanonicalPairMap R i O A I a ≫ inputGlobalMultiplication R i O A I =
      (inputPatchGroup R i O A I a).mul ≫ inputInclusion R i O A I a := by
  apply (cancel_epi (inputProductPatchIso R i O A I a).hom).mp
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ inputGlobalMultiplication R i O A I)
      (inputCanonicalPairMap_comparison R i O A I a)).trans
        (inputGlobalMultiplication_patch R i O A I a))
end VasiuICM.TypedActualInputGlue
