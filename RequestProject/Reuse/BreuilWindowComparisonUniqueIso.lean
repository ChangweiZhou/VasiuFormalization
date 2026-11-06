import RequestProject.Reuse.BreuilConjugatedWindowMorphismLift

/-! UNCOMPILED unique Breuil isomorphism over two valid comparisons to one original window. -/
noncomputable section
namespace VasiuICM
universe uA uV uW uP

theorem breuilWindowComparisons_existsUnique_iso :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (V : Type uV) [AddCommGroup V] [Module A V]
      (W : Type uW) [AddCommGroup W] [Module A W]
      (P : Type uP) [AddCommGroup P] [Module A P],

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
        ∀ q, H1 (breuilRangeRestriction A σ W V φ2 φ1 a.symm.toLinearMap hf q) = H2 q) := by
  intro A _ σ V _ _ W _ _ P _ _
  letI := ringHomTensorAddCommGroup A A σ V
  letI := ringHomTensorTargetModule A A σ V
  letI := ringHomTensorAddCommGroup A A σ W
  letI := ringHomTensorTargetModule A A σ W
  intro φ1 φ2 D1 D2 X DP B1 B2 H1 H2 hH1 hH2 hD1 hD2 hinj1 hinj2 hr1 hr2
  obtain ⟨f12, ⟨ht12, hf12, hn12, hq12⟩, hu12⟩ :=
    breuilWindowComparison_existsUnique_originalMorphism A σ V W P P
      φ1 φ2 D1 D2 X X DP DP B1 B2 H1 H2 hH1 hH2 hD1 hD2 hinj2 hr1 hr2
      LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨f21, ⟨ht21, hf21, hn21, hq21⟩, hu21⟩ :=
    breuilWindowComparison_existsUnique_originalMorphism A σ W V P P
      φ2 φ1 D2 D1 X X DP DP B2 B1 H2 H1 hH2 hH1 hD2 hD1 hinj1 hr2 hr1
      LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl)
  have hn12' (z) : B2 (ringHomTensorMap A A σ V W f12 z) = B1 z := hn12 z
  have hn21' (z) : B1 (ringHomTensorMap A A σ W V f21 z) = B2 z := hn21 z
  have h21 : f21.comp f12 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply hinj1
    apply B1.injective
    change B1 (φ1 (f21 (f12 v))) = B1 (φ1 v)
    rw [← hf21, hn21', ← hf12, hn12']
  have h12 : f12.comp f21 = LinearMap.id := by
    apply LinearMap.ext
    intro w
    apply hinj2
    apply B2.injective
    change B2 (φ2 (f12 (f21 w))) = B2 (φ2 w)
    rw [← hf12, hn12', ← hf21, hn21']
  let a : V ≃ₗ[A] W := LinearEquiv.ofLinear f12 f21 h12 h21
  refine ⟨a, ⟨hf12, hn12', hq12, hf21, hn21', hq21⟩, ?_⟩
  intro a' ha'
  have hta : ringHomTensorMap A A σ V W a'.toLinearMap =
      (B2.symm.toLinearMap.comp (LinearMap.id : P →ₗ[A] P)).comp B1.toLinearMap := by
    apply LinearMap.ext
    intro z
    apply B2.injective
    change B2 (ringHomTensorMap A A σ V W a'.toLinearMap z) = B2 (B2.symm (B1 z))
    rw [ha'.2.1, LinearEquiv.apply_symm_apply]
  have heq : a'.toLinearMap = f12 := hu12 a'.toLinearMap
    ⟨hta, ha'.1, ha'.2.1, ha'.2.2.1⟩
  apply LinearEquiv.ext
  intro v
  exact LinearMap.congr_fun heq v

end VasiuICM
#print axioms VasiuICM.breuilWindowComparisons_existsUnique_iso
