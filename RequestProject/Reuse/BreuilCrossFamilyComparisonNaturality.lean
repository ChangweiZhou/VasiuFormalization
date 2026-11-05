import RequestProject.Reuse.BreuilWindowComparisonUniqueIso

/-! UNCOMPILED cross-family naturality over a common original window family. -/
noncomputable section
namespace VasiuICM
universe uA uJ uV uW uP

theorem breuilCrossFamilyComparison_naturality :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (J : Type uJ)
      (V : J → Type uV) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
      (W : J → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
      (P : J → Type uP) [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)],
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
    (c j).toLinearMap.comp f1 = f2.comp (c i).toLinearMap := by
  intro A _ σ J V _ _ W _ _ P _ _ TV TW
  letI : ∀ i, AddCommGroup (TV i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
  letI : ∀ i, Module A (TV i) := fun i => ringHomTensorTargetModule A A σ (V i)
  letI : ∀ i, AddCommGroup (TW i) := fun i => ringHomTensorAddCommGroup A A σ (W i)
  letI : ∀ i, Module A (TW i) := fun i => ringHomTensorTargetModule A A σ (W i)
  intro φ1 φ2 B1 B2 c hinj hc hn i j g f1 f2 hf1 hf2 hn1 hn2
  apply LinearMap.ext
  intro v
  apply hinj j
  apply (B2 j).injective
  change B2 j (φ2 j (c j (f1 v))) = B2 j (φ2 j (f2 (c i v)))
  calc
    B2 j (φ2 j (c j (f1 v))) = B1 j (φ1 j (f1 v)) := by
      rw [← hc j, hn j]
    _ = g (B1 i (φ1 i v)) := by
      rw [← hf1, hn1]
    _ = g (B2 i (φ2 i (c i v))) := by
      rw [← hc i, hn i]
    _ = B2 j (φ2 j (f2 (c i v))) := by
      rw [← hf2, hn2]

end VasiuICM
#print axioms VasiuICM.breuilCrossFamilyComparison_naturality
