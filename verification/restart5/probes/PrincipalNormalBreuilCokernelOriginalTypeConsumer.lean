import RequestProject.Reuse.PrincipalNormalBreuilCokernel
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) (L : Type*) (T : Type*)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type*) (b : Module.Basis ι A (L × T)) [Finite ι],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let U := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    ∃ (φ : (L × T) →ₗ[A] ringHomTensorCarrier A A σ (L × T))
      (ψ : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T)),
      ψ.comp φ = E • (LinearMap.id : (L × T) →ₗ[A] (L × T)) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      Function.Injective φ ∧
      (∀ z : ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ, E • z = 0) ∧
      (∀ q : LinearMap.range (principalNormalMap A L T E),
        φ ((principalNormalCoordinateEquiv A L T E hE).symm q) = U.symm q.val) ∧
      ∃ C : (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) ≃ₗ[A] QuotSMulTop E T,
        ∀ z : ringHomTensorCarrier A A σ (L × T),
          C (Submodule.Quotient.mk z) =
            (Submodule.Quotient.mk (U z).2 : QuotSMulTop E T) :=
  principalNormalOperators_exists_breuilPair_cokernel
end VasiuICM
