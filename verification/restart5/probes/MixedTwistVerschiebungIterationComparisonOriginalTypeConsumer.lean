import RequestProject.Reuse.MixedTwistVerschiebungIterationComparison
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistScalarExtensionPower_iterate :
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
  ∀ x : P, (mixedTwistScalarExtensionPower R S f σ τ hcomm P n) (twistedVerschiebungIterate R σ P VR n x) = (twistedVerschiebungIterate S τ (ringHomTensorCarrier R S f P) VS n (ringHomTensorTmul R S f P 1 x)) := mixedTwistScalarExtensionPower_iterate R S f σ τ hcomm P
end VasiuICM
