import RequestProject.Vasiu.ActualInputGlobalLeftUnitLaw
import RequestProject.Vasiu.ActualInputGlobalRightUnitLaw
import RequestProject.Vasiu.ActualInputGlobalLeftInverseLaw
import RequestProject.Vasiu.ActualInputGlobalRightInverseLaw
import RequestProject.Vasiu.ActualInputGlobalCommutativity
import RequestProject.Vasiu.ActualInputGlobalAssociativity
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommGroup"
def inputGlobalCommGroup : CommGroupSchemeOver (actualControlledStageOpen R i O (inputStage R i O A I)).toScheme where
  carrier := inputCarrier R i O A I
  hom := inputStructure R i O A I
  one := inputGlobalUnit R i O A I
  inv := inputGlobalGroupInverse R i O A I
  mul := inputGlobalMultiplication R i O A I
  one_hom := inputGlobalUnit_over R i O A I
  inv_hom := inputGlobalGroupInverse_over R i O A I
  mul_hom := inputGlobalMultiplication_over R i O A I
  one_mul := inputGlobalLeftUnit R i O A I
  mul_one := inputGlobalRightUnit R i O A I
  inv_mul_cancel := inputGlobalLeftInverseLaw R i O A I
  mul_inv_cancel := inputGlobalRightInverseLaw R i O A I
  mul_assoc := inputGlobalAssociativity R i O A I
  mul_comm := inputGlobalCommutativity R i O A I
end VasiuICM.TypedActualInputGlue
