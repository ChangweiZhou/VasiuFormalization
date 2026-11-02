import RequestProject.Vasiu.ActualInputGlobalInverse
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

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalInverse_over"
theorem inputGlobalInverse_over :
    inputGlobalInverse R i O A I ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) = (OriginalControlledSource.originalRestriction R i O A).hom := by
  apply (inputOriginalCover R i O A).hom_ext
  intro a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I)) (inputGlobalInverse_patch R i O A I a)).trans
      (inputLocalInverse_over R i O A I a))
end VasiuICM.TypedActualInputGlue
