import RequestProject.Reuse.PrincipalNormalBreuilCokernelBasis
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) (L : Type*) (T : Type*)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type*) (b : Module.Basis ι A (L × T)) [Finite ι]
      (κ : Type*) (bT : Module.Basis κ A T) [Finite κ],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let U := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    ∃ (φ : (L × T) →ₗ[A] ringHomTensorCarrier A A σ (L × T))
      (ψ : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T)),
      ψ.comp φ = E • (LinearMap.id : (L × T) →ₗ[A] (L × T)) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      Function.Injective φ ∧
      (∀ q : LinearMap.range (principalNormalMap A L T E),
        φ ((principalNormalCoordinateEquiv A L T E hE).symm q) = U.symm q.val) ∧
      ∃ ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) E,
      letI := ht.module
      ∃ C : (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ)
        ≃ₗ[A ⧸ Ideal.span {E}] QuotSMulTop E T,
        (∀ z : ringHomTensorCarrier A A σ (L × T),
          C (Submodule.Quotient.mk z) =
            (Submodule.Quotient.mk (U z).2 : QuotSMulTop E T)) ∧
        ∃ β : Module.Basis κ (A ⧸ Ideal.span {E})
          (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ),
          (∀ i, β i = Submodule.Quotient.mk (U.symm (0, bT i))) ∧
          Module.Finite (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) ∧
          Module.Free (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) :=
  principalNormalOperators_exists_breuilPair_cokernel_basis
end VasiuICM
