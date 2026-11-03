import RequestProject.Vasiu.ActualInputGlobalProper
import RequestProject.Vasiu.ActualInputGlobalSmooth
import RequestProject.Vasiu.ActualInputGlobalConnected
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian"
def inputGlobalAbelian : AbelianSchemeCore (actualControlledStageOpen R i O (inputStage R i O A I)).toScheme where
  toCommGroupSchemeOver := inputGlobalCommGroup R i O A I
  smooth_hom := inputStructure_smooth R i O A I
  isProper_hom := inputStructure_proper R i O A I
  connected_fibres := inputStructure_connected_fibres R i O A I
end VasiuICM.TypedActualInputGlue
