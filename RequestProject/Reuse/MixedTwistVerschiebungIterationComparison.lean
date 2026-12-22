import RequestProject.Reuse.MixedTwistVerschiebungStepComparison
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
theorem mixedTwistScalarExtensionPower_iterate :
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
  ∀ x : P, (mixedTwistScalarExtensionPower R S f σ τ hcomm P n) (twistedVerschiebungIterate R σ P VR n x) = (twistedVerschiebungIterate S τ (ringHomTensorCarrier R S f P) VS n (ringHomTensorTmul R S f P 1 x)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  intro VR VS hV n
  induction n with
  | zero =>
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ 0) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ 0) P
      letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ 0) (ringHomTensorCarrier R S f P)
      letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ 0) (ringHomTensorCarrier R S f P)
      letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ 0) (ringHomTensorCarrier R S f P)) f
      intro x
      rw [twistedVerschiebungIterate_zero, twistedVerschiebungIterate_zero]
      simpa only [map_one] using! mixedTwistScalarExtensionPower_tmul R S f σ τ hcomm P 0 1 x
  | succ n ih =>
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
      intro x
      rw [twistedVerschiebungIterate_succ, twistedVerschiebungIterate_succ]
      exact (mixedTwistScalarExtensionPower_step R S f σ τ hcomm P VR VS hV n (twistedVerschiebungIterate R σ P VR n x)).trans
        (congrArg (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS) (ih x))
end VasiuICM
set_option pp.universes true
#check @VasiuICM.mixedTwistScalarExtensionPower_iterate
#print axioms VasiuICM.mixedTwistScalarExtensionPower_iterate
