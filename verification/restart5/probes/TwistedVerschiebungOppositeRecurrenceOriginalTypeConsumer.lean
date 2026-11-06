import RequestProject.Reuse.TwistedVerschiebungOppositeRecurrence
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_twistedVerschiebungIterate_succ_outer :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (n : ℕ),
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  ∀ x : P,
    (twistedVerschiebungIterate R σ P V (n+1)) x = (twistedCoefficientOuterFlatten R σ P n) ((ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)) (V x)) := twistedVerschiebungIterate_succ_outer R σ P

def consume_twistedVerschiebungIterate_succ_outer_linear :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (n : ℕ),
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  (twistedVerschiebungIterate R σ P V (n+1)) = (twistedCoefficientOuterFlatten R σ P n).toLinearMap.comp ((ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)).comp V) := twistedVerschiebungIterate_succ_outer_linear R σ P

end VasiuICM
