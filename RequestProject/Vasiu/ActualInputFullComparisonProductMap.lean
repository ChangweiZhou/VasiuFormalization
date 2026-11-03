import RequestProject.Vasiu.ActualInputFullComparisonProductCover
import RequestProject.Reuse.OriginalPairComparisonMap
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputOriginalToFullPairMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ⟶
      pullback (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom :=
  pullback.map _ _ _ _ (inputOriginalToFullGroupMap R i O A I a) (inputOriginalToFullGroupMap R i O A I a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputOriginalToFullGroupReadback R i O A I a).over.symm
    (inputOriginalToFullGroupReadback R i O A I a).over.symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullOriginalProductIso_pair"
theorem inputFullOriginalProductIso_pair (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullOriginalProductIso R i O A I a).hom ≫ inputOriginalToFullPairMap R i O A I a =
      (inputFullProductCover R i O A I).f a :=
  originalPairComparison_map (inputFullGroup R i O A I).hom
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
    (inputFullOriginalPatchIso R i O A I a) (inputFullOriginalPatchIso_inv_snd R i O A I a)
    (inputOriginalToFullGroupMap R i O A I a) (inputOriginalToFullGroupReadback R i O A I a).over
    (inputFullOriginalPatchIso_inv_fst R i O A I a)
end VasiuICM.TypedActualInputGlue
