import RequestProject.Reuse.NormalOriginalSourceTensorFiniteFree

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    Module.Basis (l ⊕ t) B (ringHomTensorCarrier A B f P) :=
  normalOriginalSourceTensorBasis A B f l t P e

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    Module.Finite B (ringHomTensorCarrier A B f P) ∧
      Module.Free B (ringHomTensorCarrier A B f P) :=
  normalOriginalSourceTensor_finite_free A B f l t P e

end VasiuICM
