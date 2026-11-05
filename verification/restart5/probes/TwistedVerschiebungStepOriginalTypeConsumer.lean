import RequestProject.Reuse.TwistedVerschiebungStep
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
def consume_twistedVerschiebungStep (τ : W →+* W) :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  (P →ₗ[W] (ringHomTensorCarrier W W σ P)) →
  letI := ringHomTensorAddCommGroup W W τ P;
  letI := ringHomTensorTargetModule W W τ P;
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P;
  letI := ringHomTensorTargetModule W W (τ.comp σ) P;
  (ringHomTensorCarrier W W τ P) →ₗ[W] (ringHomTensorCarrier W W (τ.comp σ) P) := twistedVerschiebungStep W σ P τ

def consume_twistedVerschiebungStep_tmul (τ : W →+* W) :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)),
  letI := ringHomTensorAddCommGroup W W τ P;
  letI := ringHomTensorTargetModule W W τ P;
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P;
  letI := ringHomTensorTargetModule W W (τ.comp σ) P;
  ∀ (w : W) (x : P),
    twistedVerschiebungStep W σ P τ V (ringHomTensorTmul W W τ P w x) =
      ringHomTensorFlatten W W W σ τ P (ringHomTensorTmul W W τ (ringHomTensorCarrier W W σ P) w (V x)) := twistedVerschiebungStep_tmul W σ P τ

def consume_twistedVerschiebungSecond :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  (P →ₗ[W] (ringHomTensorCarrier W W σ P)) →
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P;
  letI := ringHomTensorTargetModule W W (σ.comp σ) P;
  P →ₗ[W] (ringHomTensorCarrier W W (σ.comp σ) P) := twistedVerschiebungSecond W σ P

def consume_twistedVerschiebungSecond_apply :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)),
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P;
  letI := ringHomTensorTargetModule W W (σ.comp σ) P;
  ∀ x : P,
    twistedVerschiebungSecond W σ P V x = twistedVerschiebungStep W σ P σ V (V x) := twistedVerschiebungSecond_apply W σ P

end VasiuICM
