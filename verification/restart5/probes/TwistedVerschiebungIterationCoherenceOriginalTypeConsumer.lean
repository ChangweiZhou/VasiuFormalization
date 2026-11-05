import RequestProject.Reuse.TwistedVerschiebungIterationCoherence
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]

def consume_ringHomTensorFlatten_identity_outer :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W ((RingHom.id W).comp σ) P
    letI := ringHomTensorTargetModule W W ((RingHom.id W).comp σ) P
    ∀ z : ringHomTensorCarrier W W σ P,
      ringHomTensorFlatten W W W σ (RingHom.id W) P
        (ringHomTensorIdentityUnit W (ringHomTensorCarrier W W σ P) z) = z := ringHomTensorFlatten_identity_outer W σ P

def consume_twistedVerschiebungIterate_one :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ V : P →ₗ[W] ringHomTensorCarrier W W σ P,
      twistedVerschiebungIterate W σ P V 1 = V := twistedVerschiebungIterate_one W σ P

def consume_twistedVerschiebungIterate_two :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (σ.comp σ) P
    letI := ringHomTensorTargetModule W W (σ.comp σ) P
    ∀ V : P →ₗ[W] ringHomTensorCarrier W W σ P,
      twistedVerschiebungIterate W σ P V 2 = twistedVerschiebungSecond W σ P V := twistedVerschiebungIterate_two W σ P

end VasiuICM
