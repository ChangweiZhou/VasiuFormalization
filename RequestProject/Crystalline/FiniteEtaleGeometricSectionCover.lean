/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
The proof of schemeSection_eq_of_apply_eq is adapted from lines 47–77 of
P2M/Sol/S_WeierstrassCurve_DrinfeldGlobal_isDrinfeldBasis_of_isPointsEval_of_nsmul_eq_one_of_linComb_inj.lean,
upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09 to expose disjointness and coverage of actual geometric
sections independently of the elliptic-curve construction.
-/
import RequestProject.Crystalline.FiniteEtaleSchemeGeometricCardinality
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Actual geometric sections cover a finite scheme

Sections over a field with intersecting ranges coincide. Over an algebraically
closed field, every point of a finite scheme is the value of a section: the
scheme is locally Artinian, so Mathlib's construction of a rational point from
a closed point applies. In particular a bijective enumeration of the actual
sections of a finite étale scheme gives a disjoint and exhaustive family.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- Two sections over a field agreeing at its unique point are equal. -/
theorem schemeSection_eq_of_apply_eq
    (f : X ⟶ Spec (CommRingCat.of K)) (g₁ g₂ : Spec (CommRingCat.of K) ⟶ X)
    (h₁ : g₁ ≫ f = 𝟙 _) (h₂ : g₂ ≫ f = 𝟙 _) (s : Spec (CommRingCat.of K))
    (h : g₁ s = g₂ s) : g₁ = g₂ := by
  obtain ⟨⟨x₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₁
  obtain ⟨⟨x₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₂
  simp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk, Scheme.Hom.comp_base,
    TopCat.coe_comp, Function.comp_apply, Scheme.fromSpecResidueField_apply] at h
  subst h
  simp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk] at h₁ h₂ ⊢
  suffices hφ : φ₁ = φ₂ by rw [hφ]
  set ψ := Spec.preimage (X.fromSpecResidueField x₁ ≫ f) with hψ
  have hψ' : Spec.map ψ = X.fromSpecResidueField x₁ ≫ f := Spec.map_preimage _
  have e₁ : ψ ≫ φ₁ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ', Spec.map_id, ← h₁, Category.assoc]
  have e₂ : ψ ≫ φ₂ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ', Spec.map_id, ← h₂, Category.assoc]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  have hinj : Function.Injective φ₁.hom := φ₁.hom.injective
  have hc : ψ.hom (φ₁.hom c) = c := by
    apply hinj
    change (ψ ≫ φ₁).hom (φ₁.hom c) = φ₁.hom c
    rw [e₁]; rfl
  calc φ₁.hom c = (ψ ≫ φ₂).hom (φ₁.hom c) := by rw [e₂]; rfl
    _ = φ₂.hom (ψ.hom (φ₁.hom c)) := rfl
    _ = φ₂.hom c := by rw [hc]

/-- An injective family of actual sections over any field has disjoint ranges. -/
theorem schemeSections_disjoint_of_injective
    (f : X ⟶ Spec (CommRingCat.of K)) {ι : Type*}
    (k : ι → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hk : Function.Injective k) :
    Pairwise fun i j => Disjoint (Set.range (k i).1) (Set.range (k j).1) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
  apply hij
  apply hk
  apply Subtype.ext
  apply schemeSection_eq_of_apply_eq f _ _ (k i).2 (k j).2 y
  simpa only [Subsingleton.elim z y] using! h

/-- Evaluation identifies the actual sections of a finite scheme over an
algebraically closed field with all its underlying points. -/
theorem finiteScheme_section_eval_bijective [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f]
    (s : Spec (CommRingCat.of K)) :
    Function.Bijective
      (fun p : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f => p.1 s) := by
  letI : IsLocallyArtinian X := IsLocallyArtinian.of_locallyQuasiFinite f
  constructor
  · intro p q h
    exact Subtype.ext (schemeSection_eq_of_apply_eq f _ _ p.2 q.2 s h)
  · intro x
    exact ⟨⟨pointOfClosedPoint f x isClosed_singleton,
      pointOfClosedPoint_comp f x isClosed_singleton⟩,
      pointOfClosedPoint_apply f x isClosed_singleton s⟩

/-- A surjective family of actual geometric sections covers the finite scheme. -/
theorem finiteScheme_sections_cover_of_surjective [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] {ι : Type*}
    (k : ι → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hk : Function.Surjective k) :
    ∀ x : X, ∃ i y, (k i).1 y = x := by
  intro x
  obtain ⟨p, hp⟩ :=
    (finiteScheme_section_eval_bijective f (IsLocalRing.closedPoint K)).2 x
  obtain ⟨i, rfl⟩ := hk p
  exact ⟨i, IsLocalRing.closedPoint K, hp⟩

/-- The set-theoretic disjoint-cover input for a geometric divisor basis.
The result applies, in particular, to finite étale schemes; étaleness is not
needed for this underlying-point assertion. -/
theorem finiteScheme_sections_disjoint_cover [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] {ι : Type*}
    (k : ι → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hk : Function.Bijective k) :
    (Pairwise fun i j => Disjoint (Set.range (k i).1) (Set.range (k j).1)) ∧
      (∀ x : X, ∃ i y, (k i).1 y = x) :=
  ⟨schemeSections_disjoint_of_injective f k hk.1,
    finiteScheme_sections_cover_of_surjective f k hk.2⟩

end VasiuICM
