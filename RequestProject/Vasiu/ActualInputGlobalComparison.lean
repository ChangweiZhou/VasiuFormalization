import RequestProject.Vasiu.ActualInputGlobalInverseLaws
import RequestProject.Vasiu.ActualInputGlobalForwardGround
import RequestProject.Vasiu.ActualInputGlobalInverseGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

/-- The exact controlled global comparison. This is a scheme isomorphism over F,
not an extension to all O or a descended group structure on the stage model. -/
def inputGlobalComparison : inputFullModel R i O A I ≅
    (OriginalControlledSource.originalRestriction R i O A).carrier where
  hom := inputGlobalForward R i O A I
  inv := inputGlobalInverse R i O A I
  hom_inv_id := inputGlobalForward_inverse R i O A I
  inv_hom_id := inputGlobalInverse_forward R i O A I

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_over"
theorem inputGlobalComparison_over :
    (inputGlobalComparison R i O A I).hom ≫
      (OriginalControlledSource.originalRestriction R i O A).hom =
    pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) :=
  inputGlobalForward_over R i O A I
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_inv_over"
theorem inputGlobalComparison_inv_over :
    (inputGlobalComparison R i O A I).inv ≫
      pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) =
    (OriginalControlledSource.originalRestriction R i O A).hom :=
  inputGlobalInverse_over R i O A I
end VasiuICM.TypedActualInputGlue
