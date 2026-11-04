import RequestProject.Reuse.BreuilFixedComparisonLiftCoherence
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (σ : A →+* A)
      (J : Type*) (V : J → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
      (P : J → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)],
    let T := fun i => ringHomTensorCarrier A A σ (V i)
    letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
    letI : ∀ i, Module A (T i) := fun i => ringHomTensorTargetModule A A σ (V i)
    ∀ (φ : ∀ i, V i →ₗ[A] T i) (B : ∀ i, T i ≃ₗ[A] P i),
    (∀ i, Function.Injective (φ i)) →
      (∀ (i j : J) (g : P i →ₗ[A] P j) (f1 f2 : V i →ₗ[A] V j),
        (∀ v, ringHomTensorMap A A σ (V i) (V j) f1 (φ i v) = φ j (f1 v)) →
        (∀ v, ringHomTensorMap A A σ (V i) (V j) f2 (φ i v) = φ j (f2 v)) →
        (∀ z, B j (ringHomTensorMap A A σ (V i) (V j) f1 z) = g (B i z)) →
        (∀ z, B j (ringHomTensorMap A A σ (V i) (V j) f2 z) = g (B i z)) → f1 = f2) ∧
      (∀ (i : J) (f : V i →ₗ[A] V i),
        (∀ v, ringHomTensorMap A A σ (V i) (V i) f (φ i v) = φ i (f v)) →
        (∀ z, B i (ringHomTensorMap A A σ (V i) (V i) f z) = B i z) →
        f = LinearMap.id) ∧
      (∀ (i j l : J) (g12 : P i →ₗ[A] P j) (g23 : P j →ₗ[A] P l)
        (f12 : V i →ₗ[A] V j) (f23 : V j →ₗ[A] V l)
        (hf12 : ∀ v, ringHomTensorMap A A σ (V i) (V j) f12 (φ i v) = φ j (f12 v))
        (hf23 : ∀ v, ringHomTensorMap A A σ (V j) (V l) f23 (φ j v) = φ l (f23 v)),
        (∀ z, B j (ringHomTensorMap A A σ (V i) (V j) f12 z) = g12 (B i z)) →
        (∀ z, B l (ringHomTensorMap A A σ (V j) (V l) f23 z) = g23 (B j z)) →
        ∃ hfcomp : ∀ v, ringHomTensorMap A A σ (V i) (V l) (f23.comp f12) (φ i v) = φ l ((f23.comp f12) v),
          (∀ z, B l (ringHomTensorMap A A σ (V i) (V l) (f23.comp f12) z) = (g23.comp g12) (B i z)) ∧
          breuilRangeRestriction A σ (V i) (V l) (φ i) (φ l) (f23.comp f12) hfcomp =
            (breuilRangeRestriction A σ (V j) (V l) (φ j) (φ l) f23 hf23).comp
              (breuilRangeRestriction A σ (V i) (V j) (φ i) (φ j) f12 hf12) ∧
          (∀ f13 : V i →ₗ[A] V l,
            (∀ v, ringHomTensorMap A A σ (V i) (V l) f13 (φ i v) = φ l (f13 v)) →
            (∀ z, B l (ringHomTensorMap A A σ (V i) (V l) f13 z) = (g23.comp g12) (B i z)) →
            f13 = f23.comp f12)) :=
  breuilFixedComparison_lift_coherence
end VasiuICM
