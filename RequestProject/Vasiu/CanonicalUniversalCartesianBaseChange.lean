import RequestProject.Vasiu.CanonicalUniversalBaseChangeStability
import RequestProject.Vasiu.CanonicalBaseChangeModuleNaturality

/-! Universal canonical base change is invariant under actual cartesian
realizations, including a carrier isomorphism over the unchanged base. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem canonicalBaseChange_isIso_after_cartesian_baseChange
    {X S Y T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (f : Y ⟶ X) (g : T ⟶ S) (H : IsPullback q f g p)
    (M : X.Modules)
    (hM : ∀ {B : Scheme.{u}} (b : B ⟶ S),
      IsIso (pushforwardBaseChangeHom p (pullback.snd p b)
        (pullback.fst p b) b pullback.condition M))
    {B : Scheme.{u}} (b : B ⟶ T) :
    IsIso (pushforwardBaseChangeHom q (pullback.snd q b)
      (pullback.fst q b) b pullback.condition
      ((Scheme.Modules.pullback f).obj M)) := by
  letI : IsIso (pushforwardBaseChangeHom p q f g H.w.symm M) :=
    (canonicalBaseChange_isIso_iff_chosen_pullback p q f g H M).mpr (hM g)
  let Houter : IsPullback (pullback.snd q b)
      (pullback.fst q b ≫ f) (b ≫ g) p :=
    (IsPullback.of_hasPullback q b).flip.paste_vert H
  have hout := (canonicalBaseChange_isIso_iff_chosen_pullback p
    (pullback.snd q b) (pullback.fst q b ≫ f) (b ≫ g) Houter M).mpr (hM (b ≫ g))
  exact (canonicalBaseChange_pasting_isIso_iff_second p q f g
    (pullback.snd q b) (pullback.fst q b) b H.w.symm pullback.condition M).mp hout

theorem canonicalBaseChange_isIso_of_over_base_iso
    {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (e : Y ≅ X) (he : e.hom ≫ p = q)
    (M : X.Modules) (N : Y.Modules)
    (J : (Scheme.Modules.pullback e.hom).obj M ≅ N)
    (hM : ∀ {B : Scheme.{u}} (b : B ⟶ S),
      IsIso (pushforwardBaseChangeHom p (pullback.snd p b)
        (pullback.fst p b) b pullback.condition M))
    {B : Scheme.{u}} (b : B ⟶ S) :
    IsIso (pushforwardBaseChangeHom q (pullback.snd q b)
      (pullback.fst q b) b pullback.condition N) := by
  let H : IsPullback q e.hom (𝟙 S) p :=
    IsPullback.of_vert_isIso ⟨by simpa only [Category.comp_id] using! he.symm⟩
  apply (pushforwardBaseChangeHom_isIso_iff_of_moduleIso q
    (pullback.snd q b) (pullback.fst q b) b pullback.condition J).mp
  exact canonicalBaseChange_isIso_after_cartesian_baseChange p q e.hom (𝟙 S) H M hM b

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_after_cartesian_baseChange
#print axioms VasiuICM.canonicalBaseChange_isIso_of_over_base_iso
