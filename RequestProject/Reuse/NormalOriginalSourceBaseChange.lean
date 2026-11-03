import RequestProject.Reuse.NormalOriginalSourceReduction
import RequestProject.Reuse.ScalarExtensionBasisReadback
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

def normalOriginalSourceBaseChange :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ringHomTensorCarrier A B f P ≃ₗ[B] ((l → B) × (t → B)) :=
  ringHomTensorBasesEquiv A B f P ((l → B) × (t → B))
    (((Pi.basisFun A l).prod (Pi.basisFun A t)).map e)
    ((Pi.basisFun B l).prod (Pi.basisFun B t))

theorem normalOriginalSourceBaseChange_tmul (b : B) (v : P) :
    normalOriginalSourceBaseChange A B f l t P e (ringHomTensorTmul A B f P b v) =
      b • normalOriginalSourceReduction A B f l t P e v := by
  apply ringHomTensorBasesEquiv_tmul_readback A B f P ((l → B) × (t → B))
    (((Pi.basisFun A l).prod (Pi.basisFun A t)).map e)
    ((Pi.basisFun B l).prod (Pi.basisFun B t))
    (normalOriginalSourceReduction A B f l t P e)
  intro i
  rw [Module.Basis.map_apply]
  change finiteCoordinateReduction A B f l t (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  exact finiteCoordinateReduction_basis A B f l t i

end VasiuICM
