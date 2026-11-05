import RequestProject.Reuse.TwistedVerschiebungIterationNaturality
noncomputable section
namespace VasiuICM
namespace TwistedVerschiebungIterationNaturalityOriginalConsumer
universe uW uP uP2
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (P2 : Type uP2) [AddCommGroup P2] [Module W P2]
  (a : P →ₗ[W] P2)
theorem twistedVerschiebungIterate_natural_originalType :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P)
      (V2 : P2 →ₗ[W] ringHomTensorCarrier W W σ P2),
      (ringHomTensorMap W W σ P P2 a).comp V = V2.comp a →
      ∀ n : ℕ,
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P2
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P2
    (ringHomTensorMap W W (twistedCoefficientPower W σ n) P P2 a).comp
        (twistedVerschiebungIterate W σ P V n) =
      (twistedVerschiebungIterate W σ P2 V2 n).comp a := by
  exact VasiuICM.twistedVerschiebungIterate_natural W σ P P2 a
end TwistedVerschiebungIterationNaturalityOriginalConsumer
end VasiuICM
