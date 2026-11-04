import RequestProject.Reuse.BreuilWindowComparisonUniqueIso
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (V : Type*) [AddCommGroup V] [Module A V]
      (W : Type*) [AddCommGroup W] [Module A W]
      (P : Type*) [AddCommGroup P] [Module A P],

    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    ∀ (φ1 : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (φ2 : W →ₗ[A] ringHomTensorCarrier A A σ W)
      (D1 : LinearMap.range φ1 →ₛₗ[σ] ringHomTensorCarrier A A σ V)
      (D2 : LinearMap.range φ2 →ₛₗ[σ] ringHomTensorCarrier A A σ W)
      (X : Submodule A P)
      (DP : X →ₛₗ[σ] P)
      (B1 : ringHomTensorCarrier A A σ V ≃ₗ[A] P)
      (B2 : ringHomTensorCarrier A A σ W ≃ₗ[A] P)
      (H1 : LinearMap.range φ1 ≃ₗ[A] X)
      (H2 : LinearMap.range φ2 ≃ₗ[A] X),
    (∀ q, (H1 q : P) = B1 (q : ringHomTensorCarrier A A σ V)) →
    (∀ q, (H2 q : P) = B2 (q : ringHomTensorCarrier A A σ W)) →
    (∀ q, B1 (D1 q) = DP (H1 q)) →
    (∀ q, B2 (D2 q) = DP (H2 q)) →
    Function.Injective φ1 →
    Function.Injective φ2 →
    (∀ v, D1 (φ1.rangeRestrict v) = ringHomTensorTmul A A σ V 1 v) →
    (∀ w, D2 (φ2.rangeRestrict w) = ringHomTensorTmul A A σ W 1 w) →
    ∃! a : V ≃ₗ[A] W,
      (∀ v, ringHomTensorMap A A σ V W a.toLinearMap (φ1 v) = φ2 (a v)) ∧
      (∀ z, B2 (ringHomTensorMap A A σ V W a.toLinearMap z) = B1 z) ∧
      (∀ hf : ∀ v, ringHomTensorMap A A σ V W a.toLinearMap (φ1 v) = φ2 (a v),
        ∀ q, H2 (breuilRangeRestriction A σ V W φ1 φ2 a.toLinearMap hf q) = H1 q) ∧
      (∀ w, ringHomTensorMap A A σ W V a.symm.toLinearMap (φ2 w) = φ1 (a.symm w)) ∧
      (∀ z, B1 (ringHomTensorMap A A σ W V a.symm.toLinearMap z) = B2 z) ∧
      (∀ hf : ∀ w, ringHomTensorMap A A σ W V a.symm.toLinearMap (φ2 w) = φ1 (a.symm w),
        ∀ q, H1 (breuilRangeRestriction A σ W V φ2 φ1 a.symm.toLinearMap hf q) = H2 q) :=
  breuilWindowComparisons_existsUnique_iso
end VasiuICM
