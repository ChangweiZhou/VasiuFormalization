import RequestProject.Reuse.BreuilPairChoiceComparison
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (V : Type*) [AddCommGroup V] [Module A V]
      (W : Type*) [AddCommGroup W] [Module A W]
      (Q : Type*) [AddCommGroup Q] [Module A Q]
      (a1 : V ≃ₗ[A] Q) (a2 : W ≃ₗ[A] Q),
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ1 : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (ψ1 : ringHomTensorCarrier A A σ V →ₗ[A] V)
      (φ2 : W →ₗ[A] ringHomTensorCarrier A A σ W)
      (ψ2 : ringHomTensorCarrier A A σ W →ₗ[A] W)
      (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q),
    let a1σ := ringHomTensorMap A A σ V Q a1.toLinearMap
    let a2σ := ringHomTensorMap A A σ W Q a2.toLinearMap
    (∀ v, a1σ (φ1 v) = φ (a1 v)) →
    (∀ z, a1 (ψ1 z) = ψ (a1σ z)) →
    (∀ w, a2σ (φ2 w) = φ (a2 w)) →
    (∀ z, a2 (ψ2 z) = ψ (a2σ z)) →
    let c := a1.trans a2.symm
    let cσ := ringHomTensorMap A A σ V W c.toLinearMap;
      (∀ v, a2 (c v) = a1 v) ∧
      cσ = (ringHomTensorMap A A σ Q W a2.symm.toLinearMap).comp a1σ ∧
      (∀ v, cσ (φ1 v) = φ2 (c v)) ∧
      (∀ z, c (ψ1 z) = ψ2 (cσ z)) ∧
      (∀ d : V →ₗ[A] W, (∀ v, a2 (d v) = a1 v) → d = c.toLinearMap) :=
  breuilPair_choiceComparison
example
    (A : Type*) [CommRing A] (σ : A →+* A)
    (V : Type*) [AddCommGroup V] [Module A V]
    (W : Type*) [AddCommGroup W] [Module A W]
    (X : Type*) [AddCommGroup X] [Module A X]
    (Q : Type*) [AddCommGroup Q] [Module A Q]
    (a1 : V ≃ₗ[A] Q) (a2 : W ≃ₗ[A] Q) (a3 : X ≃ₗ[A] Q) :
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    letI := ringHomTensorAddCommGroup A A σ X
    letI := ringHomTensorTargetModule A A σ X
    a1.trans a1.symm = LinearEquiv.refl A V ∧
    (a1.trans a2.symm).symm = a2.trans a1.symm ∧
    (a1.trans a2.symm).trans (a2.trans a3.symm) = a1.trans a3.symm ∧
    ringHomTensorMap A A σ V X (a1.trans a3.symm).toLinearMap =
      (ringHomTensorMap A A σ W X (a2.trans a3.symm).toLinearMap).comp
        (ringHomTensorMap A A σ V W (a1.trans a2.symm).toLinearMap) :=
  breuilChoiceComparison_coherence A σ V W X Q a1 a2 a3
end VasiuICM
