import RequestProject.Reuse.ScalarExtensionBasisReadback
import RequestProject.Reuse.NormalCoordinateOriginalReduction
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module B P]
  (e : ((l → B) × (t → B)) ≃ₗ[B] P)
local notation "C" => ((l → A) × (t → A))
local notation "CB" => ((l → B) × (t → B))

def normalCoordinateOriginalBaseChange :
    letI := ringHomTensorAddCommGroup A B r C
    letI := ringHomTensorTargetModule A B r C
    ringHomTensorCarrier A B r C ≃ₗ[B] P := by
  letI := ringHomTensorAddCommGroup A B r C
  letI := ringHomTensorTargetModule A B r C
  exact (ringHomTensorBasesEquiv A B r C CB ((Pi.basisFun A l).prod (Pi.basisFun A t))
    ((Pi.basisFun B l).prod (Pi.basisFun B t))).trans e

theorem normalCoordinateOriginalBaseChange_tmul (b : B) (v : C) :
    normalCoordinateOriginalBaseChange A B r l t P e (ringHomTensorTmul A B r C b v) =
      b • normalCoordinateOriginalReduction A B r l t P e v :=
  (congrArg e (ringHomTensorBasesEquiv_tmul_readback A B r C CB
    ((Pi.basisFun A l).prod (Pi.basisFun A t)) ((Pi.basisFun B l).prod (Pi.basisFun B t))
    (finiteCoordinateReduction A B r l t) (finiteCoordinateReduction_basis A B r l t) b v)).trans
      (e.map_smul b (finiteCoordinateReduction A B r l t v))

end VasiuICM
