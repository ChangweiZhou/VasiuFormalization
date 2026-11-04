import RequestProject.Reuse.BreuilCokernelReversePair
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] [IsDomain A]
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (ι : Type*) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ≠ 0) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q,
      (∀ z : ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ, E • z = 0) →
      Function.Injective φ ∧
      ∃! ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q,
        φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ Q →ₗ[A]
          ringHomTensorCarrier A A σ Q) ∧
        ψ.comp φ = E • (LinearMap.id : Q →ₗ[A] Q) :=
  breuilCokernel_existsUnique_reversePair
end VasiuICM
