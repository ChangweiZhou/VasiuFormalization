import RequestProject.Reuse.NormalOriginalSourceBaseChange

noncomputable section
namespace VasiuICM
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

def normalOriginalSourceTensorBasis :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    Module.Basis (l ⊕ t) B (ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  exact ((Pi.basisFun B l).prod (Pi.basisFun B t)).map
    (normalOriginalSourceBaseChange A B f l t P e).symm

include e in
theorem normalOriginalSourceTensor_finite_free :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    Module.Finite B (ringHomTensorCarrier A B f P) ∧
      Module.Free B (ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  exact ⟨Module.Finite.of_basis (normalOriginalSourceTensorBasis A B f l t P e),
    Module.Free.of_basis (normalOriginalSourceTensorBasis A B f l t P e)⟩

end VasiuICM
