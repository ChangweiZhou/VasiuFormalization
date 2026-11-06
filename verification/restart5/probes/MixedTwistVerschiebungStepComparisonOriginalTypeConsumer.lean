import RequestProject.Reuse.MixedTwistVerschiebungStepComparison
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistScalarExtensionPower_step :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  ∀ (VR : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (VS : (ringHomTensorCarrier R S f P) →ₗ[S] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))),
    (∀ x : P, VS (ringHomTensorTmul R S f P 1 x) = (mixedTwistScalarExtension R S f σ τ hcomm P) (VR x)) →
  ∀ n : ℕ,
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorAddCommGroup S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)) f
  ∀ z : (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P), (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) ((twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) VR) z) = (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS) ((mixedTwistScalarExtensionPower R S f σ τ hcomm P n) z) := mixedTwistScalarExtensionPower_step R S f σ τ hcomm P
end VasiuICM
