import RequestProject.Vasiu.ActualInputProductPatchLeft
import RequestProject.Vasiu.ActualInputProductPatchRight
import RequestProject.Vasiu.ActualInputGlobalMultiplication
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputCanonicalPairMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom ⟶ inputRelativeSquare R i O A I :=
  pullback.map (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom
    (inputStructure R i O A I) (inputStructure R i O A I)
    (inputInclusion R i O A I a) (inputInclusion R i O A I a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputStructure_patch_factor R i O A I a).symm (inputStructure_patch_factor R i O A I a).symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputCanonicalPairMap_comparison"
theorem inputCanonicalPairMap_comparison (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductPatchIso R i O A I a).hom ≫ inputCanonicalPairMap R i O A I a =
      (inputProductCover R i O A I).f a := by
  apply pullback.hom_ext
  · simpa only [inputCanonicalPairMap, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc] using!
      inputProductPatchIso_fst_inclusion R i O A I a
  · simpa only [inputCanonicalPairMap, Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc] using!
      inputProductPatchIso_snd_inclusion R i O A I a
end VasiuICM.TypedActualInputGlue
