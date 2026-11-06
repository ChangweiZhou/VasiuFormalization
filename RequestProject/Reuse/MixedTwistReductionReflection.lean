import RequestProject.Reuse.MixedTwistReductionEquiv
import RequestProject.Reuse.MixedTwistScalarExtension
import RequestProject.Reuse.RingHomTensorCoefficientReduction
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
theorem mixedTwistReductionEquiv_square :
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
  intro z
  letI := σ.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
      change (mixedTwistReductionEquiv R S A f σ τ hcomm c P) ((ringHomTensorCoefficientReduction R R A σ (c.comp f) P) (ringHomTensorTmul R R σ P a x)) =
        (ringHomTensorCoefficientReduction S S A τ c (ringHomTensorCarrier R S f P)) ((mixedTwistScalarExtension R S f σ τ hcomm P) (ringHomTensorTmul R R σ P a x))
      rw [ringHomTensorCoefficientReduction_tmul, mixedTwistReductionEquiv_tmul,
        mixedTwistScalarExtension_tmul, ringHomTensorCoefficientReduction_tmul]
      rfl

theorem mixedTwistScalarExtension_ideal_mem_iff :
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
  intro hc hcf z
  rw [ringHomTensorCoefficientReduction_mem_iff S S A τ c (ringHomTensorCarrier R S f P) hc,
    ringHomTensorCoefficientReduction_mem_iff R R A σ (c.comp f) P hcf]
  have hs := mixedTwistReductionEquiv_square R S A f σ τ hcomm c P z
  constructor
  · intro hz
    apply (mixedTwistReductionEquiv R S A f σ τ hcomm c P).injective
    rw [map_zero, hs, hz]
  · intro hz
    rw [← hs, hz, map_zero]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.mixedTwistReductionEquiv_square
#print axioms VasiuICM.mixedTwistReductionEquiv_square
#check @VasiuICM.mixedTwistScalarExtension_ideal_mem_iff
#print axioms VasiuICM.mixedTwistScalarExtension_ideal_mem_iff
