import RequestProject.Vasiu.ActualInputGlobalCommGroup
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup_carrier"
theorem inputGlobalCommGroup_carrier : (inputGlobalCommGroup R i O A I).carrier = inputCarrier R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup_hom"
theorem inputGlobalCommGroup_hom : (inputGlobalCommGroup R i O A I).hom = inputStructure R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup_one"
theorem inputGlobalCommGroup_one : (inputGlobalCommGroup R i O A I).one = inputGlobalUnit R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup_inv"
theorem inputGlobalCommGroup_inv : (inputGlobalCommGroup R i O A I).inv = inputGlobalGroupInverse R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup_mul"
theorem inputGlobalCommGroup_mul : (inputGlobalCommGroup R i O A I).mul = inputGlobalMultiplication R i O A I := rfl
end VasiuICM.TypedActualInputGlue
