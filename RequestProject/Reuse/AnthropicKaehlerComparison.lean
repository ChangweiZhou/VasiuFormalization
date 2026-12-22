/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New comparison proofs for the canonical Kähler maps selected from
anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
No new donor proof body is copied. All isomorphisms below are constructed
from actual cartesian squares and smooth relative dimension one.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerBaseChange
import RequestProject.Reuse.AnthropicKaehlerComposition

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
noncomputable section

namespace AnthropicKaehlerComparison

theorem specMap_algebraMap_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply A B C a).symm

theorem isPullback_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    {X Y Z : Scheme.{u}}
    (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (φ : X ⟶ Y)
    (hψ : IsPullback ψ gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap B C)))) :
    IsPullback (φ ≫ ψ) gX gZ (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  simpa only [specMap_algebraMap_comp] using! hφ.paste_horiz hψ

open Scheme.Hom AnthropicKaehlerComposition

/-- The ratio of two actual cartesian Kähler maps with a common relative
target. Invertibility is supplied by smooth relative dimension one. -/
def comparisonIso
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B)) (p q : Y ⟶ Z)
    (hp : IsPullback p gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq : IsPullback q gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gZ] :
    (Scheme.Modules.pullback p).obj gZ.kaehler ≅
      (Scheme.Modules.pullback q).obj gZ.kaehler :=
  kaehlerPullbackIsoOfSmoothDimensionOne gZ gY p hp ≪≫
    (kaehlerPullbackIsoOfSmoothDimensionOne gZ gY q hq).symm

@[reassoc] theorem comparisonIso_hom_comp
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B)) (p q : Y ⟶ Z)
    (hp : IsPullback p gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq : IsPullback q gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gZ] :
    (comparisonIso gZ gY p q hp hq).hom ≫ kaehlerPullbackMap gZ gY q hq.w =
      kaehlerPullbackMap gZ gY p hp.w := by
  change (_ ≪≫ _).hom ≫
    (kaehlerPullbackIsoOfSmoothDimensionOne gZ gY q hq).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- A cancellation identity for three comparisons on the same relative
scheme. This is only the common-target comparison identity; the group-law
cocycle additionally needs the actual multiplication morphisms. -/
theorem comparisonIso_trans
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B)) (p q r : Y ⟶ Z)
    (hp : IsPullback p gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq : IsPullback q gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hr : IsPullback r gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gZ] :
    comparisonIso gZ gY p q hp hq ≪≫ comparisonIso gZ gY q r hq hr =
      comparisonIso gZ gY p r hp hr := by
  apply Iso.ext
  simp only [comparisonIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]

@[reassoc] theorem pullbackComp_hom_comp_kaehlerPullbackMap
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    {X Y Z : Scheme.{u}}
    (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (φ : X ⟶ Y)
    (hψ : ψ ≫ gZ = gY ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap B C))) :
    (Scheme.Modules.pullbackComp φ ψ).hom.app gZ.kaehler ≫
        kaehlerPullbackMap gZ gX (φ ≫ ψ) (comp_square gZ gY gX ψ φ hψ hφ) =
      (Scheme.Modules.pullback φ).map (kaehlerPullbackMap gZ gY ψ hψ) ≫
        kaehlerPullbackMap gY gX φ hφ := by
  rw [kaehlerPullbackMap_comp gZ gY gX ψ φ hψ hφ]
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

/-- Compatibility of the constructed comparison with every cartesian affine
base refinement. The equation uses Mathlib's actual pullback associators.
No compatibility or isomorphism is a hypothesis. -/
theorem comparisonIso_naturality
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    {X Y Z : Scheme.{u}}
    (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (p q : Y ⟶ Z) (φ : X ⟶ Y)
    (hp : IsPullback p gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq : IsPullback q gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap B C))))
    [SmoothOfRelativeDimension 1 gZ] :
    (Scheme.Modules.pullbackComp φ p).hom.app gZ.kaehler ≫
        (comparisonIso gZ gX (φ ≫ p) (φ ≫ q)
          (isPullback_comp gZ gY gX p φ hp hφ)
          (isPullback_comp gZ gY gX q φ hq hφ)).hom =
      (Scheme.Modules.pullback φ).map (comparisonIso gZ gY p q hp hq).hom ≫
        (Scheme.Modules.pullbackComp φ q).hom.app gZ.kaehler := by
  let hqφ := isPullback_comp gZ gY gX q φ hq hφ
  letI := isIso_kaehlerPullbackMap_of_isPullback_of_smoothOfRelativeDimension_one
    gZ gX (φ ≫ q) hqφ
  apply (cancel_mono (kaehlerPullbackMap gZ gX (φ ≫ q) hqφ.w)).1
  rw [Category.assoc, comparisonIso_hom_comp,
    pullbackComp_hom_comp_kaehlerPullbackMap gZ gY gX p φ hp.w hφ.w,
    Category.assoc,
    pullbackComp_hom_comp_kaehlerPullbackMap gZ gY gX q φ hq.w hφ.w]
  rw [← Category.assoc, ← Functor.map_comp, comparisonIso_hom_comp]

end AnthropicKaehlerComparison

end
