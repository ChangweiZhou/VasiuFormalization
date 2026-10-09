/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
The first helper is retained verbatim from the pinned appLE invariant-frame
producer, lines 335–353, Git blob 21d858752d0ae9f64852dd9fd6951d34dadeaeac,
anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
New wrappers below expose only the needed pullback coherence, with no
differential, frame or compatibility hypothesis.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicIdentityEvaluationRefinement

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
noncomputable section

namespace AnthropicPullbackChain

lemma pullback_map_pullbackComp_hom_app {X' X P S : Scheme.{u}} (j : X' ⟶ X) (ι : X ⟶ P) (ι' : X' ⟶ P)
    (e : j ≫ ι = ι') (m : P ⟶ S) (L : S.Modules) :
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp ι m).app L).hom =
      ((Scheme.Modules.pullbackComp j ι).app ((Scheme.Modules.pullback m).obj L)).hom ≫
        ((Scheme.Modules.pullbackCongr e).app ((Scheme.Modules.pullback m).obj L)).hom ≫
        ((Scheme.Modules.pullbackComp ι' m).app L).hom ≫
        ((Scheme.Modules.pullbackCongr (show j ≫ ι ≫ m = ι' ≫ m by rw [← e, Category.assoc])).app L).inv ≫
        ((Scheme.Modules.pullbackComp j (ι ≫ m)).app L).inv := by
  subst e
  have h := Scheme.Modules.pseudofunctor_associativity j ι m
  rw [← Functor.isoWhiskerRight_inv, Iso.inv_comp_eq, Iso.inv_comp_eq] at h
  have hL := NatTrans.congr_app h L
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj, eqToHom_app, Category.id_comp] at hL
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.app_hom, Iso.app_inv, eqToIso.inv, eqToHom_app,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.comp_obj]
  rw [← Category.assoc, hL]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [Iso.hom_inv_id_app, Category.comp_id]

/-- Compose the actual pullback compositor with a specified equality of
scheme morphisms. This is a natural isomorphism, not a chosen identification. -/
def chainIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (e : f ≫ g = h) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f ≅ Scheme.Modules.pullback h :=
  Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr e

theorem pullback_assoc_hom {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (L : Z.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app L) ≫
        (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app L =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj L) ≫
        (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app L ≫
        (Scheme.Modules.pullbackCongr (Category.assoc f g h)).hom.app L := by
  have H := pullback_map_pullbackComp_hom_app f g (f ≫ g) rfl h L
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.app_hom, Iso.app_inv,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp] at H
  rw [H]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

@[reassoc] theorem chainIso_congr_left {X Y Z : Scheme.{u}}
    {f f' : X ⟶ Y} (ef : f = f') (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (e' : f' ≫ g = h) (L : Z.Modules) :
    (Scheme.Modules.pullbackCongr ef).hom.app ((Scheme.Modules.pullback g).obj L) ≫
        (chainIso f' g h e').hom.app L =
      (chainIso f g h e).hom.app L := by
  subst f'
  simp [Scheme.Modules.pullbackCongr]

/-- Associativity for the canonical compositors with named endpoints. -/
@[reassoc] theorem chainIso_assoc {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (egh : g ≫ h = gh) (efgh : f ≫ gh = fgh) (L : Z.Modules) :
    (Scheme.Modules.pullback f).map ((chainIso g h gh egh).hom.app L) ≫
        (chainIso f gh fgh efgh).hom.app L =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj L) ≫
        (chainIso (f ≫ g) h fgh
          (by rw [Category.assoc, egh, efgh])).hom.app L := by
  subst gh
  subst fgh
  simpa only [chainIso, Iso.trans_hom, NatTrans.comp_app,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Functor.map_comp, Functor.map_id] using pullback_assoc_hom f g h L

/-- The same associativity equation when both intermediate composites have
already been identified with actual morphisms. -/
@[reassoc] theorem chainIso_assoc_named {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (efg : f ≫ g = fg) (egh : g ≫ h = gh)
    (efgh : f ≫ gh = fgh) (efgh' : fg ≫ h = fgh) (L : Z.Modules) :
    (Scheme.Modules.pullback f).map ((chainIso g h gh egh).hom.app L) ≫
        (chainIso f gh fgh efgh).hom.app L =
      (chainIso f g fg efg).hom.app ((Scheme.Modules.pullback h).obj L) ≫
        (chainIso fg h fgh efgh').hom.app L := by
  subst fg
  simpa only [chainIso, Iso.trans_hom, NatTrans.comp_app,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] using chainIso_assoc f g h gh fgh egh efgh L

end AnthropicPullbackChain

end

