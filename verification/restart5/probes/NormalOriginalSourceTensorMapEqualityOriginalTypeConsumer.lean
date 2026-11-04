import RequestProject.Reuse.NormalOriginalSourceTensorMapEquality

noncomputable section
namespace VasiuICM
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
      (∀ v : P, normalOriginalSourceReduction A B f l' t' P' e' (u v) =
        normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P')
          l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm
          (normalOriginalSourceBaseChange A B f l' t' P' e').symm g
          (normalOriginalSourceReduction A B f l t P e v)) →
      ringHomTensorMap A B f P P' u = g :=
  normalOriginalSourceTensorMap_eq_of_reduction_square A B f l t l' t' P P' e e' u

end VasiuICM
