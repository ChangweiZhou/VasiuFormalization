import RequestProject.Reuse.TwistedVerschiebungIteration
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)

def consume_twistedCoefficientPower : ℕ → W →+* W := twistedCoefficientPower W σ

def consume_twistedCoefficientPower_zero : twistedCoefficientPower W σ 0 = RingHom.id W := twistedCoefficientPower_zero W σ

def consume_twistedCoefficientPower_succ (n : ℕ) :
    twistedCoefficientPower W σ (n+1) = (twistedCoefficientPower W σ n).comp σ := twistedCoefficientPower_succ W σ n

variable (P : Type uP) [AddCommGroup P] [Module W P]
def consume_ringHomTensorIdentityUnit :
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    P →ₗ[W] ringHomTensorCarrier W W (RingHom.id W) P := ringHomTensorIdentityUnit W P

def consume_ringHomTensorIdentityUnit_apply (x : P) :
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    ringHomTensorIdentityUnit W P x = ringHomTensorTmul W W (RingHom.id W) P 1 x := ringHomTensorIdentityUnit_apply W P x

def consume_twistedVerschiebungIterate :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) →
    (n : ℕ) →
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    P →ₗ[W] ringHomTensorCarrier W W (twistedCoefficientPower W σ n) P := twistedVerschiebungIterate W σ P

def consume_twistedVerschiebungIterate_zero :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P) (x : P),
      twistedVerschiebungIterate W σ P V 0 x = ringHomTensorTmul W W (RingHom.id W) P 1 x := twistedVerschiebungIterate_zero W σ P

def consume_twistedVerschiebungIterate_succ (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
    letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
    ∀ x : P,
      twistedVerschiebungIterate W σ P V (n+1) x =
        twistedVerschiebungStep W σ P (twistedCoefficientPower W σ n) V
          (twistedVerschiebungIterate W σ P V n x) := twistedVerschiebungIterate_succ W σ P n

end VasiuICM
