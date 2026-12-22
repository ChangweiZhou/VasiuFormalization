-- Canonical BC IsIso is invariant under genuine
-- isomorphic realization over the same target; no carrier equality is used.
import RequestProject.Vasiu.IteratedTargetPullbackIso

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Proposition-level congruence avoids dependent rewriting of square proofs. -/
theorem pushforwardBaseChangeHom_isIso_congr
    {X S Y W : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ W)
    {f f' : Y ⟶ X} {g g' : W ⟶ S}
    (hf : f = f') (hg : g = g')
    (h : f ≫ p = q ≫ g) (h' : f' ≫ p = q ≫ g') (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p q f g h M) ↔
      IsIso (pushforwardBaseChangeHom p q f' g' h' M) := by
  subst f'
  subst g'
  rfl

/-- A genuine realization iso over id changes canonical BC only by actual
isomorphism factors. This is an iff of IsIso, not merely of top-section maps. -/
theorem canonicalBaseChange_isIso_iff_realization_iso
    {X S Y Z W : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ W)
    (f : Y ⟶ X) (g : W ⟶ S) (h : f ≫ p = q ≫ g)
    (r : Z ⟶ W) (e : Z ≅ Y) (he : e.hom ≫ q = r)
    (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p r (e.hom ≫ f) ((𝟙 W) ≫ g)
      (baseChangePastingSquare p q f g r e.hom (𝟙 W) h
        (by simpa only [Category.comp_id] using! he)) M) ↔
      IsIso (pushforwardBaseChangeHom p q f g h M) := by
  let h2 : e.hom ≫ q = r ≫ 𝟙 W := by simpa only [Category.comp_id] using! he
  let H : IsPullback r e.hom (𝟙 W) q :=
    IsPullback.of_vert_isIso ⟨by simpa only [Category.comp_id] using! he.symm⟩
  haveI : IsIso (pushforwardBaseChangeHom q r e.hom (𝟙 W) h2
      ((Scheme.Modules.pullback f).obj M)) :=
    pushforwardBaseChangeHom_isIso_of_open q r e.hom (𝟙 W) H _
  rw [pushforwardBaseChangeHom_pasting p q f g r e.hom (𝟙 W) h h2 M]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]
  simpa only [Functor.id_map] using!
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackId W)
      (pushforwardBaseChangeHom p q f g h M))

/-- Projection-normalized form; equalities are transported at the proposition
level, never by identifying schemes or their module categories. -/
theorem canonicalBaseChange_isIso_iff_realization_iso_of_projections
    {X S Y Z W : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ W)
    (f : Y ⟶ X) (g : W ⟶ S) (h : f ≫ p = q ≫ g)
    (r : Z ⟶ W) (e : Z ≅ Y) (he : e.hom ≫ q = r)
    (a : Z ⟶ X) (ha : e.hom ≫ f = a)
    (h' : a ≫ p = r ≫ g) (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p r a g h' M) ↔
      IsIso (pushforwardBaseChangeHom p q f g h M) := by
  let h2 : e.hom ≫ q = r ≫ 𝟙 W := by simpa only [Category.comp_id] using! he
  exact (pushforwardBaseChangeHom_isIso_congr p r ha (Category.id_comp g)
    (baseChangePastingSquare p q f g r e.hom (𝟙 W) h h2) h' M).symm.trans
      (canonicalBaseChange_isIso_iff_realization_iso p q f g h r e he M)

/-- The direct and iterated chosen pullbacks have equivalent canonical BC
isomorphism properties, with the actual outer projection on the iterated side. -/
theorem canonicalBaseChange_iterated_target_isIso_iff
    {X S T W : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (j : W ⟶ T) (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd (pullback.snd p g) j)
      (pullback.fst (pullback.snd p g) j ≫ pullback.fst p g) (j ≫ g)
      (baseChangePastingSquare p (pullback.snd p g) (pullback.fst p g) g
        (pullback.snd (pullback.snd p g) j) (pullback.fst (pullback.snd p g) j) j
        pullback.condition pullback.condition) M) ↔
    IsIso (pushforwardBaseChangeHom p (pullback.snd p (j ≫ g))
      (pullback.fst p (j ≫ g)) (j ≫ g) pullback.condition M) := by
  exact canonicalBaseChange_isIso_iff_realization_iso_of_projections
    p (pullback.snd p (j ≫ g)) (pullback.fst p (j ≫ g)) (j ≫ g)
    pullback.condition (pullback.snd (pullback.snd p g) j)
    (iteratedTargetPullbackIso p g j) (iteratedTargetPullbackIso_hom_snd p g j)
    (pullback.fst (pullback.snd p g) j ≫ pullback.fst p g)
    (iteratedTargetPullbackIso_hom_fst p g j) _ M

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_iterated_target_isIso_iff
