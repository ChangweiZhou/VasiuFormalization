import RequestProject.Reuse.LocalBreuilCokernelResidueBasis
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (ι : Type*) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) E),
    letI := ht.module
    ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ)) ∧
      Module.Finite (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) ∧
      Module.Free (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) :=
  localBreuilCokernel_exists_nativeResidueBasis
end VasiuICM
