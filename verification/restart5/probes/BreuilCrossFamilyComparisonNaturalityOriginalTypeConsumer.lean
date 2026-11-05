import RequestProject.Reuse.BreuilCrossFamilyComparisonNaturality

noncomputable section
open VasiuICM

example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (J : Type*)
      (V : J → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
      (W : J → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
      (P : J → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)],
    let TV := fun i => ringHomTensorCarrier A A σ (V i)
    let TW := fun i => ringHomTensorCarrier A A σ (W i)
    letI : ∀ i, AddCommGroup (TV i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
    letI : ∀ i, Module A (TV i) := fun i => ringHomTensorTargetModule A A σ (V i)
    letI : ∀ i, AddCommGroup (TW i) := fun i => ringHomTensorAddCommGroup A A σ (W i)
    letI : ∀ i, Module A (TW i) := fun i => ringHomTensorTargetModule A A σ (W i)
    ∀ (φ1 : ∀ i, V i →ₗ[A] TV i) (φ2 : ∀ i, W i →ₗ[A] TW i)
      (B1 : ∀ i, TV i ≃ₗ[A] P i) (B2 : ∀ i, TW i ≃ₗ[A] P i)
      (c : ∀ i, V i ≃ₗ[A] W i),
    (∀ i, Function.Injective (φ2 i)) →
    (∀ i v, ringHomTensorMap A A σ (V i) (W i) (c i).toLinearMap (φ1 i v) = φ2 i (c i v)) →
    (∀ i z, B2 i (ringHomTensorMap A A σ (V i) (W i) (c i).toLinearMap z) = B1 i z) →
    ∀ (i j : J) (g : P i →ₗ[A] P j)
      (f1 : V i →ₗ[A] V j) (f2 : W i →ₗ[A] W j),
    (∀ v, ringHomTensorMap A A σ (V i) (V j) f1 (φ1 i v) = φ1 j (f1 v)) →
    (∀ w, ringHomTensorMap A A σ (W i) (W j) f2 (φ2 i w) = φ2 j (f2 w)) →
    (∀ z, B1 j (ringHomTensorMap A A σ (V i) (V j) f1 z) = g (B1 i z)) →
    (∀ z, B2 j (ringHomTensorMap A A σ (W i) (W j) f2 z) = g (B2 i z)) →
    (c j).toLinearMap.comp f1 = f2.comp (c i).toLinearMap :=
  breuilCrossFamilyComparison_naturality
