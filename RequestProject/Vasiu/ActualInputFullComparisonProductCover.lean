import RequestProject.Vasiu.ActualInputComparisonPatchCartesian
import RequestProject.Vasiu.OriginalProductBaseChangeComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputFullProductCover : (pullback (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom).OpenCover :=
  (chosenOriginalControlledFullOpenCover R i O).pullback₁
    (pullback.fst (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom ≫
      (inputFullGroup R i O A I).hom)
def inputFullOriginalPatchIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback (inputFullGroup R i O A I).hom
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≅
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier :=
  (inputOriginalToFullGroup_isPullback R i O A I a).isoPullback.symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullOriginalPatchIso_inv_fst"
theorem inputFullOriginalPatchIso_inv_fst (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullOriginalPatchIso R i O A I a).inv ≫ pullback.fst _ _ =
      inputOriginalToFullGroupMap R i O A I a :=
  (inputOriginalToFullGroup_isPullback R i O A I a).isoPullback_hom_fst
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullOriginalPatchIso_inv_snd"
theorem inputFullOriginalPatchIso_inv_snd (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullOriginalPatchIso R i O A I a).inv ≫ pullback.snd _ _ =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom :=
  (inputOriginalToFullGroup_isPullback R i O A I a).isoPullback_hom_snd

def inputFullOriginalProductIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputFullProductCover R i O A I).X a ≅
      pullback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
        (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom :=
  originalProductBaseChangeComparison (inputFullGroup R i O A I).hom
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
    (inputFullOriginalPatchIso R i O A I a) (inputFullOriginalPatchIso_inv_snd R i O A I a)
end VasiuICM.TypedActualInputGlue
