import RequestProject.Reuse.NormalOriginalSourceTensorMapEquality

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

theorem normalOriginalSourceTensor_reduction_of_map_eq :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P'),
      ringHomTensorMap A B f P P' u = g →
      ∀ v : P, normalOriginalSourceReduction A B f l' t' P' e' (u v) =
        normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P')
          l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm
          (normalOriginalSourceBaseChange A B f l' t' P' e').symm g
          (normalOriginalSourceReduction A B f l t P e v) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f P'
  intro g hmap v
  have hr : normalOriginalSourceBaseChange A B f l t P e
      (ringHomTensorTmul A B f P 1 v) =
      normalOriginalSourceReduction A B f l t P e v := by
    simpa only [one_smul] using! normalOriginalSourceBaseChange_tmul A B f l t P e 1 v
  have hs := congrArg (fun z => normalOriginalSourceBaseChange A B f l' t' P' e'
    (z (ringHomTensorTmul A B f P 1 v))) hmap
  have hv : normalOriginalSourceReduction A B f l' t' P' e' (u v) =
      normalOriginalSourceBaseChange A B f l' t' P' e'
        (g (ringHomTensorTmul A B f P 1 v)) := by
    simpa only [ringHomTensorMap_tmul, normalOriginalSourceBaseChange_tmul, one_smul] using! hs
  apply (normalOriginalSourceBaseChange A B f l' t' P' e').symm.injective
  rw [hv, LinearEquiv.symm_apply_apply,
    normalCoordinateMorphism_readback B (ringHomTensorCarrier A B f P)
      (ringHomTensorCarrier A B f P') l t l' t'
      (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceBaseChange A B f l' t' P' e').symm g,
    ← hr, LinearEquiv.symm_apply_apply]

theorem normalOriginalSourceTensor_normal_reduction_of_map_eq :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P'),
      ringHomTensorMap A B f P P' u = g →
      ∀ v : ((l → A) × (t → A)),
        finiteCoordinateReduction A B f l' t'
          (normalCoordinateMorphism A P P' l t l' t' e e' u v) =
        normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P')
          l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm
          (normalOriginalSourceBaseChange A B f l' t' P' e').symm g (finiteCoordinateReduction A B f l t v) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f P'
  intro g hmap v
  have hred := normalOriginalSourceTensor_reduction_of_map_eq A B f l t l' t' P P' e e' u g hmap (e v)
  simpa only [normalOriginalSourceReduction, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, normalCoordinateMorphism] using hred

end VasiuICM
