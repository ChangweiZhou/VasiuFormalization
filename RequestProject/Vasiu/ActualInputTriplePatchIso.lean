import RequestProject.Vasiu.ActualInputTripleCover
import RequestProject.Reuse.OriginalTripleComparisonMap
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputTriplePatchIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTripleCover R i O A I).X a ≅ cubeOver (inputPatchGroup R i O A I a).hom :=
  originalTripleBaseChangeComparison (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputPatchGroup R i O A I a).hom (inputStagePatchIso R i O A I a).symm
    (inputStagePatchIso_hom_snd R i O A I a)
def inputCanonicalTripleMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    cubeOver (inputPatchGroup R i O A I a).hom ⟶ inputRelativeCube R i O A I :=
  operationTripleMap (inputPatchGroup R i O A I a).hom (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputInclusion R i O A I a) (inputStructure_patch_factor R i O A I a)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputCanonicalTripleMap_comparison"
theorem inputCanonicalTripleMap_comparison (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTriplePatchIso R i O A I a).hom ≫ inputCanonicalTripleMap R i O A I a =
      (inputTripleCover R i O A I).f a :=
  originalTripleComparison_map (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputPatchGroup R i O A I a).hom (inputStagePatchIso R i O A I a).symm
    (inputStagePatchIso_hom_snd R i O A I a) (inputInclusion R i O A I a)
    (inputStructure_patch_factor R i O A I a) (inputStagePatchIso_hom_fst R i O A I a)
end VasiuICM.TypedActualInputGlue
