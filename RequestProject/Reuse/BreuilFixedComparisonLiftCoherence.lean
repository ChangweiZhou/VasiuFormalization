import RequestProject.Reuse.BreuilRangeRestrictionFunctorial

/-! UNCOMPILED coherence of original lifts under a fixed comparison family. -/
noncomputable section
namespace VasiuICM
universe uA uJ uV uP

theorem breuilFixedComparison_lift_coherence :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (J : Type uJ) (V : J → Type uV) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
      (P : J → Type uP) [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)],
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
            f13 = f23.comp f12)) := by
  intro A _ σ J V _ _ P _ _ T
  letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
  letI : ∀ i, Module A (T i) := fun i => ringHomTensorTargetModule A A σ (V i)
  intro φ B hinj
  have hu (i j : J) (g : P i →ₗ[A] P j) (f1 f2 : V i →ₗ[A] V j)
      (hf1 : ∀ v, ringHomTensorMap A A σ (V i) (V j) f1 (φ i v) = φ j (f1 v))
      (hf2 : ∀ v, ringHomTensorMap A A σ (V i) (V j) f2 (φ i v) = φ j (f2 v))
      (hn1 : ∀ z, B j (ringHomTensorMap A A σ (V i) (V j) f1 z) = g (B i z))
      (hn2 : ∀ z, B j (ringHomTensorMap A A σ (V i) (V j) f2 z) = g (B i z)) : f1 = f2 := by
    apply LinearMap.ext
    intro v
    apply hinj j
    apply (B j).injective
    rw [← hf1, ← hf2, hn1, hn2]
  refine ⟨hu, ?_, ?_⟩
  · intro i f hf hn
    apply hu i i LinearMap.id f LinearMap.id hf
    · intro v
      rw [ringHomTensorMap_id]
      rfl
    · exact hn
    · intro z
      rw [ringHomTensorMap_id]
      rfl
  · intro i j l g12 g23 f12 f23 hf12 hf23 hn12 hn23
    obtain ⟨hfcomp, hrest⟩ := breuilRangeRestriction_composition A σ (V i) (V j) (V l)
      (φ i) (φ j) (φ l) f12 f23 hf12 hf23
    have hncomp : ∀ z, B l (ringHomTensorMap A A σ (V i) (V l) (f23.comp f12) z) =
        (g23.comp g12) (B i z) := by
      intro z
      rw [ringHomTensorMap_comp]
      change B l (ringHomTensorMap A A σ (V j) (V l) f23
        (ringHomTensorMap A A σ (V i) (V j) f12 z)) = g23 (g12 (B i z))
      rw [hn23, hn12]
    refine ⟨hfcomp, hncomp, hrest, ?_⟩
    intro f13 hf13 hn13
    exact hu i l (g23.comp g12) f13 (f23.comp f12) hf13 hfcomp hn13 hncomp

end VasiuICM
#print axioms VasiuICM.breuilFixedComparison_lift_coherence
