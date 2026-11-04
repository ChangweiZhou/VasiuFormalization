import RequestProject.Reuse.NormalOriginalSourceTensorMorphismIntertwining

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (g : P →ₗ[A] P')

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : ringHomTensorCarrier A B f P,
      normalOriginalSourceBaseChange A B f l' t' P' e' (ringHomTensorMap A B f P P' g x) =
        normalOriginalSourceMorphismReduction A B f l t l' t' P P' e e' g (normalOriginalSourceBaseChange A B f l t P e x) :=
  normalOriginalSourceTensorMap_intertwining A B f l t l' t' P P' e e' g

end VasiuICM
