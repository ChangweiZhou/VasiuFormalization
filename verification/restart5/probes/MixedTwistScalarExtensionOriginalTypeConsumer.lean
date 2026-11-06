import RequestProject.Reuse.MixedTwistScalarExtension
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistScalarExtension :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R σ P;
  letI := ringHomTensorTargetModule R R σ P;
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R σ P) →ₗ[R] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) := mixedTwistScalarExtension R S f σ τ hcomm P

def consume_mixedTwistScalarExtension_tmul :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R σ P;
  letI := ringHomTensorTargetModule R R σ P;
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f;
  ∀ (a : R) (x : P),
    mixedTwistScalarExtension R S f σ τ hcomm P (ringHomTensorTmul R R σ P a x) =
      ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) (f a) (ringHomTensorTmul R S f P 1 x) := mixedTwistScalarExtension_tmul R S f σ τ hcomm P

def reconstruct_mixedTwistScalarExtension :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R σ P;
  letI := ringHomTensorTargetModule R R σ P;
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R σ P) →ₗ[R] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  exact {
    toFun := mixedTwistScalarExtension R S f σ τ hcomm P
    map_add' := (mixedTwistScalarExtension R S f σ τ hcomm P).map_add
    map_smul' := (mixedTwistScalarExtension R S f σ τ hcomm P).map_smul }
end VasiuICM
