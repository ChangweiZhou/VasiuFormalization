import RequestProject.Reuse.TwistedVerschiebungOuterInterchange
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_twistedCoefficientOuterFlatten_step (n : ℕ) :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ (n+1))) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ (n+1))) P
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ (n+1)).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ (n+1)).comp σ) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+2)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+2)) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+2)) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+2)) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ (n+2))) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ (n+2))) P
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ (n+2)).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ (n+2)).comp σ) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+2)) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+2)) (ringHomTensorCarrier R R σ P)
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (z : (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P))),
    (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ (n+1)) V) ((twistedCoefficientOuterFlatten R σ P n) z) =
      (twistedCoefficientOuterFlatten R σ P (n+1)) ((ringHomTensorMap R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) V)) z) := twistedCoefficientOuterFlatten_step R σ P n

end VasiuICM
