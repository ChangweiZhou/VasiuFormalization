import RequestProject.Reuse.TwistedVerschiebungOptionalNilpotence
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
variable (P : Type uP) [AddCommGroup P] [Module W P]
def consume_twistedVerschiebungRangeInIdeal (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) → Prop := twistedVerschiebungRangeInIdeal W σ P J n

def consume_twistedVerschiebungOptionalNilpotent (J : Ideal W) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) → Prop := twistedVerschiebungOptionalNilpotent W σ P J

def consume_twistedVerschiebungRangeInIdeal_succ (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      twistedVerschiebungRangeInIdeal W σ P J n V →
      twistedVerschiebungRangeInIdeal W σ P J (n+1) V := twistedVerschiebungRangeInIdeal_succ W σ P J n

def consume_twistedVerschiebungOptionalNilpotent_iff_positive (J : Ideal W) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      twistedVerschiebungOptionalNilpotent W σ P J V ↔
      ∃ n, 0 < n ∧ twistedVerschiebungRangeInIdeal W σ P J n V := twistedVerschiebungOptionalNilpotent_iff_positive W σ P J

def consume_twistedVerschiebungRangeInIdeal_iff_quotient_zero (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    twistedVerschiebungRangeInIdeal W σ P J n V ↔
      (J • (⊤ : Submodule W (ringHomTensorCarrier W W
        (twistedCoefficientPower W σ n) P))).mkQ.comp
          (twistedVerschiebungIterate W σ P V n) = 0 := twistedVerschiebungRangeInIdeal_iff_quotient_zero W σ P J n

end VasiuICM
