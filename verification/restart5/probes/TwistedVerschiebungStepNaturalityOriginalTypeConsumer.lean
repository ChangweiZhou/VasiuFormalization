import RequestProject.Reuse.TwistedVerschiebungStepNaturality
noncomputable section
namespace VasiuICM
namespace TwistedVerschiebungStepNaturalityOriginalConsumer
universe uW uP uP2
variable (W : Type uW) [CommRing W] (σ τ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (P2 : Type uP2) [AddCommGroup P2] [Module W P2]
  (a : P →ₗ[W] P2)
theorem ringHomTensorFlatten_map_natural_originalType :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    letI := ringHomTensorAddCommGroup W W τ P
    letI := ringHomTensorTargetModule W W τ P
    letI := ringHomTensorAddCommGroup W W τ P2
    letI := ringHomTensorTargetModule W W τ P2
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
    letI := ringHomTensorTargetModule W W (τ.comp σ) P
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
    letI := ringHomTensorTargetModule W W (τ.comp σ) P2
    (ringHomTensorMap W W (τ.comp σ) P P2 a).comp (ringHomTensorFlatten W W W σ τ P).toLinearMap =
      (ringHomTensorFlatten W W W σ τ P2).toLinearMap.comp (ringHomTensorMap W W τ (ringHomTensorCarrier W W σ P) (ringHomTensorCarrier W W σ P2) (ringHomTensorMap W W σ P P2 a)) := by
  exact VasiuICM.ringHomTensorFlatten_map_natural W σ τ P P2 a

theorem twistedVerschiebungStep_natural_originalType :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    letI := ringHomTensorAddCommGroup W W τ P
    letI := ringHomTensorTargetModule W W τ P
    letI := ringHomTensorAddCommGroup W W τ P2
    letI := ringHomTensorTargetModule W W τ P2
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
    letI := ringHomTensorTargetModule W W (τ.comp σ) P
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
    letI := ringHomTensorTargetModule W W (τ.comp σ) P2
    ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)) (V2 : P2 →ₗ[W] (ringHomTensorCarrier W W σ P2)),
      (ringHomTensorMap W W σ P P2 a).comp V = V2.comp a →
      (ringHomTensorMap W W (τ.comp σ) P P2 a).comp (twistedVerschiebungStep W σ P τ V) =
        (twistedVerschiebungStep W σ P2 τ V2).comp (ringHomTensorMap W W τ P P2 a) := by
  exact VasiuICM.twistedVerschiebungStep_natural W σ τ P P2 a

end TwistedVerschiebungStepNaturalityOriginalConsumer
end VasiuICM
