--  Top bijectivity transfers between genuine
-- isomorphic cartesian realizations; carrier schemes are never identified.
import RequestProject.Vasiu.IteratedTargetPullbackIso

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem canonicalBaseChange_top_bijective_congr
    {X S Y T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    {f f' : Y ⟶ X} {g g' : T ⟶ S} (hf : f = f') (hg : g = g')
    (h : f ≫ p = q ≫ g) (h' : f' ≫ p = q ≫ g') (M : X.Modules) :
    Function.Bijective (Hom.app (pushforwardBaseChangeHom p q f g h M) ⊤) ↔
      Function.Bijective (Hom.app (pushforwardBaseChangeHom p q f' g' h' M) ⊤) := by
  subst f'
  subst g'
  rfl

private theorem pullbackId_map_app_bijective
    {W : Scheme.{u}} {M N : W.Modules} (φ : M ⟶ N)
    (hφ : Function.Bijective (Hom.app φ ⊤)) :
    Function.Bijective (Hom.app ((Scheme.Modules.pullback (𝟙 W)).map φ) ⊤) := by
  let α := Hom.app ((Scheme.Modules.pullback (𝟙 W)).map φ) ⊤
  let em := Hom.app ((Scheme.Modules.pullbackId W).hom.app M) ⊤
  let en := Hom.app ((Scheme.Modules.pullbackId W).hom.app N) ⊤
  have hem : Function.Bijective em := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hen : Function.Bijective en := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have heq : (fun x => en (α x)) = (fun x => Hom.app φ ⊤ (em x)) := by
    funext x
    have hh := congrArg (fun k => Hom.app k ⊤ x)
      ((Scheme.Modules.pullbackId W).hom.naturality φ)
    exact hh
  have hc : Function.Bijective (fun x => en (α x)) := by
    rw [heq]
    exact hφ.comp hem
  exact (Function.Bijective.of_comp_iff' hen α).mp hc

/-- The changed realization is an iso over the SAME base W. Pasting with
its canonical open-square map transfers top bijectivity of the direct BC. -/
theorem canonicalBaseChange_top_bijective_of_realization_iso
    {X S Y Z W : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ W)
    (f : Y ⟶ X) (g : W ⟶ S) (h : f ≫ p = q ≫ g)
    (r : Z ⟶ W) (e : Z ≅ Y) (he : e.hom ≫ q = r)
    (M : X.Modules)
    (hβ : Function.Bijective (Hom.app (pushforwardBaseChangeHom p q f g h M) ⊤)) :
    Function.Bijective (Hom.app
      (pushforwardBaseChangeHom p r (e.hom ≫ f) ((𝟙 W) ≫ g)
        (baseChangePastingSquare p q f g r e.hom (𝟙 W) h
          (by simpa only [Category.comp_id] using! he)) M) ⊤) := by
  let h2 : e.hom ≫ q = r ≫ 𝟙 W := by simpa only [Category.comp_id] using! he
  let H : IsPullback r e.hom (𝟙 W) q :=
    IsPullback.of_vert_isIso ⟨by simpa only [Category.comp_id] using! he.symm⟩
  have hi0 : Function.Bijective (Hom.app
      ((Scheme.Modules.pullbackComp (𝟙 W) g).inv.app ((Scheme.Modules.pushforward p).obj M)) ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hi1 : Function.Bijective (Hom.app
      ((Scheme.Modules.pullback (𝟙 W)).map (pushforwardBaseChangeHom p q f g h M)) ⊤) :=
    pullbackId_map_app_bijective _ hβ
  have hi2 : Function.Bijective (Hom.app
      (pushforwardBaseChangeHom q r e.hom (𝟙 W) h2 ((Scheme.Modules.pullback f).obj M)) ⊤) := by
    haveI : IsIso (pushforwardBaseChangeHom q r e.hom (𝟙 W) h2
        ((Scheme.Modules.pullback f).obj M)) :=
      pushforwardBaseChangeHom_isIso_of_open q r e.hom (𝟙 W) H _
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hi3 : Function.Bijective (Hom.app
      ((Scheme.Modules.pushforward r).map ((Scheme.Modules.pullbackComp e.hom f).hom.app M)) ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hp := pushforwardBaseChangeHom_pasting p q f g r e.hom (𝟙 W) h h2 M
  rw [hp]
  simpa only [Hom.comp_app,CategoryTheory.comp_apply,Function.comp_def] using! hi3.comp (hi2.comp (hi1.comp hi0))

/-- Exact chosen-direct versus actual-iterated top comparison. Only scheme
projection equalities are rewritten; the distinct carrier types stay distinct. -/
theorem canonicalBaseChange_iterated_target_top_bijective
    {X S T W : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (j : W ⟶ T) (M : X.Modules)
    (hβ : Function.Bijective (Hom.app
      (pushforwardBaseChangeHom p (pullback.snd p (j ≫ g))
        (pullback.fst p (j ≫ g)) (j ≫ g) pullback.condition M) ⊤)) :
    Function.Bijective (Hom.app
      (pushforwardBaseChangeHom p (pullback.snd (pullback.snd p g) j)
        (pullback.fst (pullback.snd p g) j ≫ pullback.fst p g) (j ≫ g)
        (baseChangePastingSquare p (pullback.snd p g) (pullback.fst p g) g
          (pullback.snd (pullback.snd p g) j) (pullback.fst (pullback.snd p g) j) j
          pullback.condition pullback.condition) M) ⊤) := by
  have H := canonicalBaseChange_top_bijective_of_realization_iso
    p (pullback.snd p (j ≫ g)) (pullback.fst p (j ≫ g)) (j ≫ g)
    pullback.condition (pullback.snd (pullback.snd p g) j)
    (iteratedTargetPullbackIso p g j) (iteratedTargetPullbackIso_hom_snd p g j) M hβ
  exact (canonicalBaseChange_top_bijective_congr p _
    (iteratedTargetPullbackIso_hom_fst p g j) (Category.id_comp (j ≫ g)) _ _ M).mp H

end VasiuICM

#print axioms VasiuICM.canonicalBaseChange_iterated_target_top_bijective
