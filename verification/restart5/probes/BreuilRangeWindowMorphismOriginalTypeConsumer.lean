import RequestProject.Reuse.BreuilRangeWindowMorphism
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A) (E : A)
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (R : Type*) [AddCommGroup R] [Module A R],
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    letI := ringHomTensorAddCommGroup A A σ R
    letI := ringHomTensorTargetModule A A σ R
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q)
      (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
      (ψ' : ringHomTensorCarrier A A σ R →ₗ[A] R)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (F : ringHomTensorCarrier A A σ Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (F' : ringHomTensorCarrier A A σ R →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (f : Q →ₗ[A] R),
    Function.Injective φ' →
    (∀ z, φ (ψ z) = E • z) →
    (∀ z, φ' (ψ' z) = E • z) →
    (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
    (∀ r, D' (φ'.rangeRestrict r) = ringHomTensorTmul A A σ R 1 r) →
    (∀ z, F z = ringHomTensorTmul A A σ Q 1 (ψ z)) →
    (∀ z, F' z = ringHomTensorTmul A A σ R 1 (ψ' z)) →
    let fσ := ringHomTensorMap A A σ Q R f
    (∀ q, fσ (φ q) = φ' (f q)) →
      (∀ z, f (ψ z) = ψ' (fσ z)) ∧
      ∃ h : LinearMap.range φ →ₗ[A] LinearMap.range φ',
        (∀ q, (h q : ringHomTensorCarrier A A σ R) = fσ (q : ringHomTensorCarrier A A σ Q)) ∧
        (∀ q, h (φ.rangeRestrict q) = φ'.rangeRestrict (f q)) ∧
        (∀ q, fσ (D q) = D' (h q)) ∧
        (∀ z, fσ (F z) = F' (fσ z)) :=
  breuilRangeWindow_morphismSquares
end VasiuICM
