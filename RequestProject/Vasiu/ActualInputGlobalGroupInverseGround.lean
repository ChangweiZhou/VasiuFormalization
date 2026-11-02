import RequestProject.Vasiu.ActualInputGlobalGroupInverse
import RequestProject.Vasiu.ActualInputLocalUnitInverseGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalGroupInverse_over"
theorem inputGlobalGroupInverse_over :
    inputGlobalGroupInverse R i O A I ≫ inputStructure R i O A I = inputStructure R i O A I := by
  apply (inputGlue R i O A I).openCover.hom_ext
  intro a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ inputStructure R i O A I) (inputGlobalGroupInverse_patch R i O A I a)).trans
      (inputLocalGroupInverse_over R i O A I a))
end VasiuICM.TypedActualInputGlue
