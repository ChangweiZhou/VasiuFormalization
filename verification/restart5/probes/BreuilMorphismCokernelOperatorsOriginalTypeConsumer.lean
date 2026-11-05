import RequestProject.Reuse.BreuilMorphismCokernelOperators
noncomputable section
namespace VasiuICM

example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A) (E : A)
      (Q0 : Type*) (Q1 : Type*)
      [AddCommGroup Q0] [Module A Q0] [AddCommGroup Q1] [Module A Q1],
    let T0 := ringHomTensorCarrier A A σ Q0
    let T1 := ringHomTensorCarrier A A σ Q1
    letI := ringHomTensorAddCommGroup A A σ Q0
    letI := ringHomTensorAddCommGroup A A σ Q1
    letI := ringHomTensorTargetModule A A σ Q0
    letI := ringHomTensorTargetModule A A σ Q1
    ∀ (φ0 : Q0 →ₗ[A] T0) (ψ0 : T0 →ₗ[A] Q0)
      (φ1 : Q1 →ₗ[A] T1) (ψ1 : T1 →ₗ[A] Q1)
      (g : Q0 →ₗ[A] Q1),
    (∀ z, φ0 (ψ0 z) = E • z) →
    (∀ z, φ1 (ψ1 z) = E • z) →
    Function.Injective φ1 →
    let gσ := ringHomTensorMap A A σ Q0 Q1 g
    (∀ q, gσ (φ0 q) = φ1 (g q)) →
    let M := Q1 ⧸ LinearMap.range g
    let N := T1 ⧸ LinearMap.range gσ
    letI := ringHomTensorAddCommGroup A A σ M
    letI := ringHomTensorTargetModule A A σ M
    (∀ z, g (ψ0 z) = ψ1 (gσ z)) ∧
    ∃ C : N ≃ₗ[A] ringHomTensorCarrier A A σ M,
    ∃ Φ : M →ₗ[A] ringHomTensorCarrier A A σ M,
    ∃ Ψ : ringHomTensorCarrier A A σ M →ₗ[A] M,
      (∀ z : T1, C (Submodule.Quotient.mk z) =
        ringHomTensorMap A A σ Q1 M (LinearMap.range g).mkQ z) ∧
      (∀ (a : A) (q : Q1),
        C (Submodule.Quotient.mk (ringHomTensorTmul A A σ Q1 a q)) =
          ringHomTensorTmul A A σ M a (Submodule.Quotient.mk q)) ∧
      (∀ q : Q1, Φ (Submodule.Quotient.mk q) = C (Submodule.Quotient.mk (φ1 q))) ∧
      (∀ z : T1, Ψ (C (Submodule.Quotient.mk z)) = Submodule.Quotient.mk (ψ1 z)) ∧
      Φ.comp Ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ M →ₗ[A] ringHomTensorCarrier A A σ M) ∧
      Ψ.comp Φ = E • (LinearMap.id : M →ₗ[A] M) :=
  breuilMorphism_exists_cokernelOperators
end VasiuICM
