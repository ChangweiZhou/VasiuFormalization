import RequestProject.Vasiu.ActualInputGlobalAbelian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_toCommGroupSchemeOver"
theorem inputGlobalAbelian_toCommGroupSchemeOver : (inputGlobalAbelian R i O A I).toCommGroupSchemeOver = inputGlobalCommGroup R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_carrier"
theorem inputGlobalAbelian_carrier : (inputGlobalAbelian R i O A I).carrier = inputCarrier R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_hom"
theorem inputGlobalAbelian_hom : (inputGlobalAbelian R i O A I).hom = inputStructure R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_one"
theorem inputGlobalAbelian_one : (inputGlobalAbelian R i O A I).one = inputGlobalUnit R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_inv"
theorem inputGlobalAbelian_inv : (inputGlobalAbelian R i O A I).inv = inputGlobalGroupInverse R i O A I := rfl

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalAbelian_mul"
theorem inputGlobalAbelian_mul : (inputGlobalAbelian R i O A I).mul = inputGlobalMultiplication R i O A I := rfl
end VasiuICM.TypedActualInputGlue
