import RequestProject.Reuse.BreuilConjugatedWindowMorphismLift
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (V : Type*) [AddCommGroup V] [Module A V]
      (W : Type*) [AddCommGroup W] [Module A W]
      (P : Type*) [AddCommGroup P] [Module A P]
      (R : Type*) [AddCommGroup R] [Module A R],
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    ∀ (φ1 : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (φ2 : W →ₗ[A] ringHomTensorCarrier A A σ W)
      (D1 : LinearMap.range φ1 →ₛₗ[σ] ringHomTensorCarrier A A σ V)
      (D2 : LinearMap.range φ2 →ₛₗ[σ] ringHomTensorCarrier A A σ W)
      (X : Submodule A P) (Y : Submodule A R)
      (DP : X →ₛₗ[σ] P) (DR : Y →ₛₗ[σ] R)
      (B1 : ringHomTensorCarrier A A σ V ≃ₗ[A] P)
      (B2 : ringHomTensorCarrier A A σ W ≃ₗ[A] R)
      (H1 : LinearMap.range φ1 ≃ₗ[A] X)
      (H2 : LinearMap.range φ2 ≃ₗ[A] Y),
    (∀ q, (H1 q : P) = B1 (q : ringHomTensorCarrier A A σ V)) →
    (∀ q, (H2 q : R) = B2 (q : ringHomTensorCarrier A A σ W)) →
    (∀ q, B1 (D1 q) = DP (H1 q)) →
    (∀ q, B2 (D2 q) = DR (H2 q)) →
    Function.Injective φ2 →
    (∀ v, D1 (φ1.rangeRestrict v) = ringHomTensorTmul A A σ V 1 v) →
    (∀ w, D2 (φ2.rangeRestrict w) = ringHomTensorTmul A A σ W 1 w) →
    ∀ (g : P →ₗ[A] R) (gQ : X →ₗ[A] Y),
    (∀ q : X, (gQ q : R) = g (q : P)) →
    (∀ q : X, g (DP q) = DR (gQ q)) →
    let g0 := (B2.symm.toLinearMap.comp g).comp B1.toLinearMap;
    ∃! f : V →ₗ[A] W,
      ringHomTensorMap A A σ V W f = g0 ∧
      (∀ v, ringHomTensorMap A A σ V W f (φ1 v) = φ2 (f v)) ∧
      (∀ z, B2 (ringHomTensorMap A A σ V W f z) = g (B1 z)) ∧
      (∀ hf : ∀ v, ringHomTensorMap A A σ V W f (φ1 v) = φ2 (f v),
        ∀ q, H2 (breuilRangeRestriction A σ V W φ1 φ2 f hf q) = gQ (H1 q)) :=
  breuilWindowComparison_existsUnique_originalMorphism
end VasiuICM
