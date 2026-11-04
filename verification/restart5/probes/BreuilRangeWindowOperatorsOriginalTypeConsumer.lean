import RequestProject.Reuse.BreuilRangeWindowOperators
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] [IsDomain A]
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (ι : Type*) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ≠ 0) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) E),
    ∃ ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q,
    ∃ F : ringHomTensorCarrier A A σ Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q,
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ Q →ₗ[A]
        ringHomTensorCarrier A A σ Q) ∧
      ψ.comp φ = E • (LinearMap.id : Q →ₗ[A] Q) ∧
      (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) ∧
      (∀ v, F v = ringHomTensorTmul A A σ Q 1 (ψ v)) ∧
      (∀ v, E • v ∈ LinearMap.range φ) ∧
      (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier A A σ Q)
        (q : LinearMap.range φ), (q : ringHomTensorCarrier A A σ Q) = (a : A) • v →
        D q = principalDividedFrobenius A E hE σ a • F v) ∧
      Submodule.span A (Set.range D) = ⊤ :=
  breuilCokernel_exists_rangeWindowOperators
end VasiuICM
