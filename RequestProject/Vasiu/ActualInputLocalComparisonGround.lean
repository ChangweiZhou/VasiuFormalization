import RequestProject.Vasiu.ActualInputLocalComparisonData
import RequestProject.Vasiu.ActualInputNativeComponentReadbacks
import RequestProject.Vasiu.ActualInputPatchComparisonReadbacks
import RequestProject.Vasiu.ActualInputSourceInverseGround
import RequestProject.Reuse.GenericLocalComparison
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalComparison_over"
theorem inputLocalComparison_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputLocalComparison R i O A I a).hom ≫
      (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≫
        (OriginalControlledSource.originalRestriction R i O A).hom) =
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) :=
  CategoryTheory.localComparison_hom_base
    (inputNativeComponentIso R i O A I a) (inputPatchFullIso R i O A I a)
    (inputOriginalComponentIso R i O A a)
    _ _ _ _ ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputNativeComponentIso_full R i O A I a) (inputPatchFullIso_over R i O A I a)
    (inputOriginalComponentIso_inv_base R i O A a)
end VasiuICM.TypedActualInputGlue
