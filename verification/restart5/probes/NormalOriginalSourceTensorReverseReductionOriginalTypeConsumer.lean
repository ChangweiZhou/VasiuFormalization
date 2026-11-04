import RequestProject.Reuse.NormalOriginalSourceTensorReverseReduction

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP uP2
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (u : P →ₗ[A] P')

example :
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
          (normalOriginalSourceReduction A B f l t P e v) :=
  normalOriginalSourceTensor_reduction_of_map_eq A B f l t l' t' P P' e e' u

example :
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
          (normalOriginalSourceBaseChange A B f l' t' P' e').symm g (finiteCoordinateReduction A B f l t v) :=
  normalOriginalSourceTensor_normal_reduction_of_map_eq A B f l t l' t' P P' e e' u

end VasiuICM
