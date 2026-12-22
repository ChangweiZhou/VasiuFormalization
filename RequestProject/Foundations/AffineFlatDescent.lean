import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Affineness after faithfully flat affine base change

This is the affine descent step needed to descend the integral map from the
all-level Vasiu component without imposing local finite type. The proof uses
flat base change for global sections and descent of isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace VasiuICM.FlatBaseChange

universe u

/-- Flat base change over an affine base preserves global sections of a
quasi-compact quasi-separated scheme as an actual ring pushout. -/
theorem isPushout_appTop_of_flat
    {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p₁ : P ⟶ X} {p₂ : P ⟶ T} (H : IsPullback p₁ p₂ f g)
    [IsAffine S] [IsAffine T] [Flat g]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    IsPushout f.appTop g.appTop p₁.appTop p₂.appTop := by
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
    (by simp) (by simp) (by simp)
    (isAffineOpen_top S) (isAffineOpen_top T)
    isCompact_univ isQuasiSeparated_univ
  have h' := (isIso_pushoutSection_iff H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
    (by simp) (by simp) (by simp)).mp h
  simpa only [Scheme.Hom.app_eq_appLE] using! h'

/-- A qcqs scheme is affine if it becomes affine after a faithfully flat
change between affine bases. No finite-presentation hypothesis is needed. -/
theorem isAffine_of_isAffine_pullback_of_flat_surjective
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [IsAffine S] [IsAffine T] [Flat g] [Surjective g]
    [CompactSpace X] [QuasiSeparatedSpace X]
    [IsAffine (pullback f g)] : IsAffine X := by
  let P := pullback f g
  let p₁ : P ⟶ X := pullback.fst f g
  let p₂ : P ⟶ T := pullback.snd f g
  have H : IsPullback p₁ p₂ f g := .of_hasPullback f g
  have hΓ := isPushout_appTop_of_flat H
  have hSpec : IsPullback (Spec.map p₁.appTop) (Spec.map p₂.appTop)
      (Spec.map f.appTop) (Spec.map g.appTop) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ hΓ
  have hOuter : IsPullback (P.toSpecΓ ≫ Spec.map p₂.appTop) p₁
      (Spec.map g.appTop) (X.toSpecΓ ≫ Spec.map f.appTop) := by
    apply H.flip.of_iso (Iso.refl P) T.isoSpec (Iso.refl X) S.isoSpec
    · simp [Scheme.isoSpec, Scheme.toSpecΓ_naturality]
    · simp
    · exact Scheme.toSpecΓ_naturality g
    · simp [Scheme.isoSpec, Scheme.toSpecΓ_naturality]
  have hUnit : IsPullback P.toSpecΓ p₁ (Spec.map p₁.appTop) X.toSpecΓ :=
    hOuter.of_right (Scheme.toSpecΓ_naturality p₁).symm hSpec.flip
  have hg : Spec.map g.appTop = T.isoSpec.inv ≫ g ≫ S.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality g]
    simp
  haveI : Flat (Spec.map g.appTop) := by rw [hg]; infer_instance
  haveI : Surjective (Spec.map g.appTop) := by rw [hg]; infer_instance
  have hcover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact :
      MorphismProperty Scheme.{u}) (Spec.map p₁.appTop) := by
    apply MorphismProperty.of_isPullback hSpec.flip
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  refine ⟨?_⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hUnit hcover (inferInstance : IsIso P.toSpecΓ)

/-- Affine morphisms descend along fpqc covers. Affine target localization
reduces the proof to the preceding Γ–Spec comparison; compactness and
quasi-separatedness of the source descend from the affine base change. -/
instance affine_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
    (P := @IsAffineHom) (P' := @Surjective ⊓ @Flat)
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  intro R S X φ f hf hbc
  let c := Spec.map φ
  letI : Surjective c := hf.1
  letI : Flat c := hf.2
  letI : IsAffineHom (pullback.fst c f) := hbc
  letI : IsAffine (pullback c f) :=
    isAffine_of_isAffineHom (pullback.fst c f)
  let q := pullback.snd c f
  letI : IsAffineHom c := inferInstanceAs (IsAffineHom (Spec.map φ))
  letI : IsAffineHom q := MorphismProperty.pullback_snd c f inferInstance
  have hp : Function.Surjective q.base :=
    (inferInstance : Surjective q).surj
  letI : QuasiSeparatedSpace X := by
    apply quasiSeparatedSpace_iff_forall_affineOpens.mpr
    intro U V
    have hU : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
    have hV : IsAffineOpen (q ⁻¹ᵁ V.1) := V.2.preimage q
    have hc : IsCompact (q.base ⁻¹' (U : Set X) ∩
        q.base ⁻¹' (V : Set X)) :=
      QuasiSeparatedSpace.inter_isCompact _ _
        (q ⁻¹ᵁ U.1).isOpen hU.isCompact (q ⁻¹ᵁ V.1).isOpen hV.isCompact
    have hi := hc.image q.continuous
    change IsCompact (q.base '' (q.base ⁻¹' (U : Set X) ∩
      q.base ⁻¹' (V : Set X))) at hi
    simpa only [← Set.preimage_inter, Set.image_preimage_eq _ hp] using! hi
  letI : CompactSpace X := ⟨by
    rw [← hp.range_eq]
    exact isCompact_range (pullback.snd c f).continuous⟩
  letI : IsAffine (pullback f c) :=
    IsAffine.of_isIso (pullbackSymmetry f c).hom
  letI : IsAffine X := isAffine_of_isAffine_pullback_of_flat_surjective f c
  infer_instance

/-- Integral morphisms descend along fpqc covers, without finite type.
Universal closedness already descends; the new content is affine descent. -/
instance integral_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsIntegralHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]
  infer_instance

end VasiuICM.FlatBaseChange

#print axioms VasiuICM.FlatBaseChange.isPushout_appTop_of_flat
#print axioms VasiuICM.FlatBaseChange.isAffine_of_isAffine_pullback_of_flat_surjective
#print axioms VasiuICM.FlatBaseChange.affine_descendsAlong_surjective_inf_flat_inf_quasiCompact
#print axioms VasiuICM.FlatBaseChange.integral_descendsAlong_surjective_inf_flat_inf_quasiCompact
