import RequestProject.Vasiu.ActualInputGlobalForward
import RequestProject.Vasiu.ActualInputLocalMapsGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalForward_over"
theorem inputGlobalForward_over :
    inputGlobalForward R i O A I ≫ (OriginalControlledSource.originalRestriction R i O A).hom = pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) := by
  apply (inputNativeCover R i O A I).hom_ext
  intro a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (OriginalControlledSource.originalRestriction R i O A).hom) (inputGlobalForward_patch R i O A I a)).trans
      (inputLocalForward_over R i O A I a))
end VasiuICM.TypedActualInputGlue
