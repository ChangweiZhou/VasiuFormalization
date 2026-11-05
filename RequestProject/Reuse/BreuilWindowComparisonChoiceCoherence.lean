import RequestProject.Reuse.BreuilWindowComparisonUniqueIso
import RequestProject.Reuse.BreuilFixedComparisonLiftCoherence

/-! UNCOMPILED coherent comparison choices over one original window. -/
noncomputable section
namespace VasiuICM
universe uA uJ uV uP

theorem breuilWindowComparisons_exists_coherentFamily :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (J : Type uJ) (V : J → Type uV)
      [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
      (P : Type uP) [AddCommGroup P] [Module A P],
    let T := fun i => ringHomTensorCarrier A A σ (V i)
    letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
    letI : ∀ i, Module A (T i) := fun i => ringHomTensorTargetModule A A σ (V i)
    ∀ (φ : ∀ i, V i →ₗ[A] T i)
      (D : ∀ i, LinearMap.range (φ i) →ₛₗ[σ] T i)
      (X : Submodule A P) (DP : X →ₛₗ[σ] P)
      (B : ∀ i, T i ≃ₗ[A] P) (H : ∀ i, LinearMap.range (φ i) ≃ₗ[A] X),
    (∀ i q, (H i q : P) = B i (q : T i)) →
    (∀ i q, B i (D i q) = DP (H i q)) →
    (∀ i, Function.Injective (φ i)) →
    (∀ i v, D i ((φ i).rangeRestrict v) = ringHomTensorTmul A A σ (V i) 1 v) →
    ∃ c : ∀ i j, V i ≃ₗ[A] V j,
      (∀ i j v, ringHomTensorMap A A σ (V i) (V j) (c i j).toLinearMap (φ i v) = φ j (c i j v)) ∧
      (∀ i j z, B j (ringHomTensorMap A A σ (V i) (V j) (c i j).toLinearMap z) = B i z) ∧
      (∀ i j (hf : ∀ v, ringHomTensorMap A A σ (V i) (V j) (c i j).toLinearMap (φ i v) = φ j (c i j v)) q,
        H j (breuilRangeRestriction A σ (V i) (V j) (φ i) (φ j) (c i j).toLinearMap hf q) = H i q) ∧
      (∀ i, c i i = LinearEquiv.refl A (V i)) ∧
      (∀ i j, c j i = (c i j).symm) ∧
      (∀ i j k, c i k = (c i j).trans (c j k)) := by
  classical
  intro A _ σ J V _ _ P _ _ T
  letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup A A σ (V i)
  letI : ∀ i, Module A (T i) := fun i => ringHomTensorTargetModule A A σ (V i)
  intro φ D X DP B H hH hD hinj hr
  have hex (i j : J) := breuilWindowComparisons_existsUnique_iso A σ (V i) (V j) P
    (φ i) (φ j) (D i) (D j) X DP (B i) (B j) (H i) (H j)
    (hH i) (hH j) (hD i) (hD j) (hinj i) (hinj j) (hr i) (hr j)
  let c : ∀ i j, V i ≃ₗ[A] V j := fun i j => Classical.choose (hex i j).exists
  have hc (i j : J) := Classical.choose_spec (hex i j).exists
  have hp (i j : J) : ∀ v, ringHomTensorMap A A σ (V i) (V j) (c i j).toLinearMap (φ i v) = φ j (c i j v) := (hc i j).1
  have hn (i j : J) : ∀ z, B j (ringHomTensorMap A A σ (V i) (V j) (c i j).toLinearMap z) = B i z := (hc i j).2.1
  have hcoh := breuilFixedComparison_lift_coherence A σ J V (fun _ => P) φ B hinj
  have hid (i : J) : c i i = LinearEquiv.refl A (V i) := by
    have h := hcoh.2.1 i (c i i).toLinearMap (hp i i) (hn i i)
    apply LinearEquiv.ext
    intro v
    exact LinearMap.congr_fun h v
  have hcomp (i j k : J) : c i k = (c i j).trans (c j k) := by
    obtain ⟨hpc, hnc, hrest, hu⟩ := hcoh.2.2 i j k LinearMap.id LinearMap.id
      (c i j).toLinearMap (c j k).toLinearMap (hp i j) (hp j k) (hn i j) (hn j k)
    have h := hu (c i k).toLinearMap (hp i k) (hn i k)
    apply LinearEquiv.ext
    intro v
    exact LinearMap.congr_fun h v
  have hsymm (i j : J) : c j i = (c i j).symm := by
    apply LinearEquiv.ext
    intro v
    apply (c i j).injective
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (fun e : V j ≃ₗ[A] V j => e v) ((hcomp j i j).symm.trans (hid j))
    exact h
  refine ⟨c, hp, hn, ?_, hid, hsymm, hcomp⟩
  intro i j hf q
  exact (hc i j).2.2.1 hf q

end VasiuICM
#print axioms VasiuICM.breuilWindowComparisons_exists_coherentFamily
