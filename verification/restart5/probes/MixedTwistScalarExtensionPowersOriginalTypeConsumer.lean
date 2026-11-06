import RequestProject.Reuse.MixedTwistScalarExtensionPowers
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
include hcomm
def consume_twistedCoefficientPower_commutes (n : ℕ) :
    f.comp (twistedCoefficientPower R σ n) = (twistedCoefficientPower S τ n).comp f := twistedCoefficientPower_commutes R S f σ τ hcomm n

variable (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistScalarExtensionPower (n : ℕ) :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P;
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P;
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) →ₗ[R] (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) := mixedTwistScalarExtensionPower R S f σ τ hcomm P n

def consume_mixedTwistScalarExtensionPower_tmul (n : ℕ) :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P;
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P;
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f;
  ∀ (a : R) (x : P),
    mixedTwistScalarExtensionPower R S f σ τ hcomm P n (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P a x) =
      ringHomTensorTmul S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P) (f a) (ringHomTensorTmul R S f P 1 x) := mixedTwistScalarExtensionPower_tmul R S f σ τ hcomm P n

def reconstruct_mixedTwistScalarExtensionPower (n : ℕ) :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P;
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P;
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) →ₗ[R] (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  exact {
    toFun := mixedTwistScalarExtensionPower R S f σ τ hcomm P n
    map_add' := (mixedTwistScalarExtensionPower R S f σ τ hcomm P n).map_add
    map_smul' := (mixedTwistScalarExtensionPower R S f σ τ hcomm P n).map_smul }
end VasiuICM
