import RequestProject.Reuse.BreuilRangeWindowFullness
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (R : Type*) [AddCommGroup R] [Module A R],
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    letI := ringHomTensorAddCommGroup A A σ R
    letI := ringHomTensorTargetModule A A σ R
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (g : ringHomTensorCarrier A A σ Q →ₗ[A] ringHomTensorCarrier A A σ R),
    Function.Injective φ' →
    (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
    (∀ r, D' (φ'.rangeRestrict r) = ringHomTensorTmul A A σ R 1 r) →
    (∀ q : LinearMap.range φ, g (q : ringHomTensorCarrier A A σ Q) ∈ LinearMap.range φ') →
    (∀ (q : LinearMap.range φ) (q' : LinearMap.range φ'),
      (q' : ringHomTensorCarrier A A σ R) = g (q : ringHomTensorCarrier A A σ Q) →
      g (D q) = D' q') →
    ∃! f : Q →ₗ[A] R,
      ringHomTensorMap A A σ Q R f = g ∧ (∀ q, g (φ q) = φ' (f q)) :=
  breuilRangeWindow_existsUnique_originalMorphism
end VasiuICM
