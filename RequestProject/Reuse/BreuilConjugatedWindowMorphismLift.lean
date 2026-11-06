import RequestProject.Reuse.BreuilRangeWindowFullness
import RequestProject.Reuse.BreuilRangeRestrictionFunctorial

/-! UNCOMPILED lift of a conjugated original-window morphism through actual comparisons. -/
noncomputable section
namespace VasiuICM
universe uA uV uW uP uR

theorem breuilWindowComparison_existsUnique_originalMorphism :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (V : Type uV) [AddCommGroup V] [Module A V]
      (W : Type uW) [AddCommGroup W] [Module A W]
      (P : Type uP) [AddCommGroup P] [Module A P]
      (R : Type uR) [AddCommGroup R] [Module A R],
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
        ∀ q, H2 (breuilRangeRestriction A σ V W φ1 φ2 f hf q) = gQ (H1 q)) := by
  intro A _ σ V _ _ W _ _ P _ _ R _ _
  letI := ringHomTensorAddCommGroup A A σ V
  letI := ringHomTensorTargetModule A A σ V
  letI := ringHomTensorAddCommGroup A A σ W
  letI := ringHomTensorTargetModule A A σ W
  intro φ1 φ2 D1 D2 X Y DP DR B1 B2 H1 H2 hH1 hH2 hD1 hD2 hinj hread1 hread2
  intro g gQ hg hD g0
  let h0 : LinearMap.range φ1 →ₗ[A] LinearMap.range φ2 :=
    (H2.symm.toLinearMap.comp gQ).comp H1.toLinearMap
  have hh (q : LinearMap.range φ1) : H2 (h0 q) = gQ (H1 q) := by
    change H2 (H2.symm (gQ (H1 q))) = gQ (H1 q)
    exact H2.apply_symm_apply _
  have hcoe (q : LinearMap.range φ1) :
      (h0 q : ringHomTensorCarrier A A σ W) = g0 (q : ringHomTensorCarrier A A σ V) := by
    apply B2.injective
    calc
      B2 (h0 q : ringHomTensorCarrier A A σ W) = (H2 (h0 q) : R) := (hH2 (h0 q)).symm
      _ = (gQ (H1 q) : R) := congrArg Subtype.val (hh q)
      _ = g (B1 (q : ringHomTensorCarrier A A σ V)) := (hg (H1 q)).trans (congrArg g (hH1 q))
      _ = B2 (g0 (q : ringHomTensorCarrier A A σ V)) := (B2.apply_symm_apply _).symm
  have hdiv (q : LinearMap.range φ1) : g0 (D1 q) = D2 (h0 q) := by
    apply B2.injective
    change B2 (B2.symm (g (B1 (D1 q)))) = B2 (D2 (h0 q))
    rw [LinearEquiv.apply_symm_apply, hD1, hD, hD2, hh]
  have hmem (q : LinearMap.range φ1) : g0 (q : ringHomTensorCarrier A A σ V) ∈ LinearMap.range φ2 :=
    hcoe q ▸ (h0 q).property
  have hcomm (q : LinearMap.range φ1) (q' : LinearMap.range φ2)
      (hq' : (q' : ringHomTensorCarrier A A σ W) = g0 (q : ringHomTensorCarrier A A σ V)) :
      g0 (D1 q) = D2 q' := by
    have heq : q' = h0 q := Subtype.ext (hq'.trans (hcoe q).symm)
    rw [heq]
    exact hdiv q
  obtain ⟨f, ⟨hftensor, hfphi⟩, huniq⟩ := breuilRangeWindow_existsUnique_originalMorphism
    A σ V W φ1 φ2 D1 D2 g0 hinj hread1 hread2 hmem hcomm
  have hf : ∀ v, ringHomTensorMap A A σ V W f (φ1 v) = φ2 (f v) := by
    intro v
    rw [hftensor]
    exact hfphi v
  have hnat (z) : B2 (ringHomTensorMap A A σ V W f z) = g (B1 z) := by
    rw [hftensor]
    exact B2.apply_symm_apply _
  refine ⟨f, ⟨hftensor, hf, hnat, ?_⟩, ?_⟩
  · intro hf' q
    apply Subtype.ext
    calc
      (H2 (breuilRangeRestriction A σ V W φ1 φ2 f hf' q) : R) =
          B2 (ringHomTensorMap A A σ V W f (q : ringHomTensorCarrier A A σ V)) := hH2 _
      _ = g (B1 (q : ringHomTensorCarrier A A σ V)) := hnat _
      _ = g (H1 q : P) := congrArg g (hH1 q).symm
      _ = (gQ (H1 q) : R) := (hg (H1 q)).symm
  · intro f' hf'
    apply huniq f'
    refine ⟨hf'.1, ?_⟩
    intro v
    rw [← hf'.1]
    exact hf'.2.1 v

end VasiuICM
#print axioms VasiuICM.breuilWindowComparison_existsUnique_originalMorphism
