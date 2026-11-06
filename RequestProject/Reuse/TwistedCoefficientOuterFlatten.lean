import RequestProject.Reuse.MixedTwistScalarExtensionPowers
import RequestProject.Reuse.RingHomTensorCoefficientCongr
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
def twistedCoefficientOuterFlatten (n : ℕ) :
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)) ≃ₗ[R] (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) := by
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  exact (ringHomTensorFlatten R R R (twistedCoefficientPower R σ n) σ P).trans
    (ringHomTensorCoefficientCongr R R (σ.comp (twistedCoefficientPower R σ n)) (twistedCoefficientPower R σ (n+1)) (twistedCoefficientPower_commutes R R σ σ σ rfl n) P)

theorem twistedCoefficientOuterFlatten_tmul (n : ℕ) (a b : R) (x : P) :
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  (twistedCoefficientOuterFlatten R σ P n) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) a (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P b x)) =
    (ringHomTensorTmul R R (twistedCoefficientPower R σ (n+1)) P ((σ b)*a) x) := by
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  simp only [twistedCoefficientOuterFlatten, LinearEquiv.trans_apply, ringHomTensorFlatten_tmul,
    ringHomTensorCoefficientCongr_tmul]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedCoefficientOuterFlatten
#print axioms VasiuICM.twistedCoefficientOuterFlatten
#check @VasiuICM.twistedCoefficientOuterFlatten_tmul
#print axioms VasiuICM.twistedCoefficientOuterFlatten_tmul
