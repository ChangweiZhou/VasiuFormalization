import RequestProject.Reuse.MixedTwistReductionReflection
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistReductionEquiv_square :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  ∀ z : (ringHomTensorCarrier R R σ P), (mixedTwistReductionEquiv R S A f σ τ hcomm c P) ((ringHomTensorCoefficientReduction R R A σ (c.comp f) P) z) = (ringHomTensorCoefficientReduction S S A τ c (ringHomTensorCarrier R S f P)) ((mixedTwistScalarExtension R S f σ τ hcomm P) z) := by
  exact mixedTwistReductionEquiv_square R S A f σ τ hcomm c P

def consume_mixedTwistScalarExtension_ideal_mem_iff :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  Function.Surjective c → Function.Surjective (c.comp f) → ∀ z : (ringHomTensorCarrier R R σ P),
    (mixedTwistScalarExtension R S f σ τ hcomm P) z ∈ (RingHom.ker c • (⊤ : Submodule S (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)))) ↔
      z ∈ (RingHom.ker (c.comp f) • (⊤ : Submodule R (ringHomTensorCarrier R R σ P))) := by
  exact mixedTwistScalarExtension_ideal_mem_iff R S A f σ τ hcomm c P

end VasiuICM
