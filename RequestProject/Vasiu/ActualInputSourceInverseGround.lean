import RequestProject.Vasiu.ActualInputSourceComponentReadbacks
import RequestProject.Reuse.GenericPullbackGroundComposition
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalComponentIso_inv_base"
theorem inputOriginalComponentIso_inv_base (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalComponentIso R i O A a).inv ≫
      (pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≫
        (OriginalControlledSource.originalRestriction R i O A).hom) =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ≫
        (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a :=
  (Category.assoc _ _ _).symm.trans
    (genericPullbackGroundComposition (OriginalControlledSource.originalRestriction R i O A).hom
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
      (inputOriginalComponentIso R i O A a)
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
      (localizedRefinedModelFullIso_inv_snd _ _ _ _ _))
end VasiuICM.TypedActualInputGlue
