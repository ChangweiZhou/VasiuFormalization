import RequestProject.Reuse.BreuilPairInverseComparison
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (V : Type*) [AddCommGroup V] [Module A V]
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (a : V ≃ₗ[A] Q),
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φV : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (ψV : ringHomTensorCarrier A A σ V →ₗ[A] V)
      (φQ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψQ : ringHomTensorCarrier A A σ Q →ₗ[A] Q),
    let aσ := ringHomTensorMap A A σ V Q a.toLinearMap
    let bσ := ringHomTensorMap A A σ Q V a.symm.toLinearMap
    (∀ v, aσ (φV v) = φQ (a v)) →
    (∀ z, a (ψV z) = ψQ (aσ z)) →
      bσ.comp aσ = LinearMap.id ∧ aσ.comp bσ = LinearMap.id ∧
      (∀ q, bσ (φQ q) = φV (a.symm q)) ∧
      (∀ z, a.symm (ψQ z) = ψV (bσ z)) :=
  breuilPair_inverseComparison
end VasiuICM
