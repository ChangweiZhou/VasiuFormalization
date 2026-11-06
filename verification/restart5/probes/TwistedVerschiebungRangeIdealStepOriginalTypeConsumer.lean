import RequestProject.Reuse.TwistedVerschiebungRangeIdealStep
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
  (I J : Ideal R) (hIJ : I ≤ Ideal.comap σ J)
include hIJ
def consume_twistedVerschiebungIterate_range_ideal_succ :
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
  LinearMap.range (twistedVerschiebungIterate R σ P V n) ≤ I • (⊤ : Submodule R (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)) →
    LinearMap.range (twistedVerschiebungIterate R σ P V (n+1)) ≤ J • (⊤ : Submodule R (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)) := twistedVerschiebungIterate_range_ideal_succ R σ P I J hIJ
end VasiuICM
