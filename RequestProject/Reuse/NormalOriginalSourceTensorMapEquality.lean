import RequestProject.Reuse.NormalOriginalSourceBaseChange
import RequestProject.Reuse.NormalCoordinateMorphismTransport
import RequestProject.Reuse.RingHomTensorSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type uL) (t : Type uT) (l' : Type uL2) (t' : Type uT2)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (u : P →ₗ[A] P')

theorem normalOriginalSourceTensorMap_eq_of_reduction_square :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P'),
      (∀ v : P, normalOriginalSourceReduction A B f l' t' P' e' (u v) =
        normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P')
          l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm
          (normalOriginalSourceBaseChange A B f l' t' P' e').symm g
          (normalOriginalSourceReduction A B f l t P e v)) →
      ringHomTensorMap A B f P P' u = g := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f P'
  intro g hred
  apply ringHomTensorSemilinear_ext_tmul_one A B f P (ringHomTensorCarrier A B f P') (RingHom.id B)
  intro v
  apply (normalOriginalSourceBaseChange A B f l' t' P' e').injective
  rw [ringHomTensorMap_tmul A B f P P' u 1 v,
    normalOriginalSourceBaseChange_tmul A B f l' t' P' e' 1 (u v), one_smul,
    hred v]
  apply (normalOriginalSourceBaseChange A B f l' t' P' e').symm.injective
  rw [LinearEquiv.symm_apply_apply,
    normalCoordinateMorphism_readback B (ringHomTensorCarrier A B f P)
      (ringHomTensorCarrier A B f P') l t l' t'
      (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceBaseChange A B f l' t' P' e').symm g]
  have hr : normalOriginalSourceBaseChange A B f l t P e (ringHomTensorTmul A B f P 1 v) =
      normalOriginalSourceReduction A B f l t P e v := by
    simpa only [one_smul] using! normalOriginalSourceBaseChange_tmul A B f l t P e 1 v
  rw [← hr, LinearEquiv.symm_apply_apply]

end VasiuICM
