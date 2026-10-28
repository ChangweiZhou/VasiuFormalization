--  Source locality for arbitrary actual cartesian
-- open neighborhoods. Neither local family nor base is replaced by an image.
import RequestProject.Vasiu.CanonicalCartesianRealizationIso
import RequestProject.Vasiu.CanonicalBaseChangePastingIso
import RequestProject.Vasiu.ModuleHomIsoOfOpenImmersions

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

private theorem chosenBaseChange_isIso_congr
    {X S T : Scheme.{u}} (p : X ⟶ S) {g g' : T ⟶ S} (h : g = g')
    (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
      (pullback.fst p g) g pullback.condition M) ↔
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g')
      (pullback.fst p g') g' pullback.condition M) := by
  subst g'
  rfl

/-- One actual cartesian open neighborhood controls the pullback of the
original canonical map to its actual inverse-image open immersion. -/
theorem canonicalBaseChange_open_immersion_pullback_isIso
    {X S T Y V : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (q : Y ⟶ V) (a : Y ⟶ X) (k : V ⟶ S) [IsOpenImmersion k]
    (H : IsPullback q a k p)
    (hlocal : ∀ {B : Scheme.{u}} (b : B ⟶ V),
      IsIso (pushforwardBaseChangeHom q (pullback.snd q b)
        (pullback.fst q b) b pullback.condition ((Scheme.Modules.pullback a).obj M))) :
    IsIso ((Scheme.Modules.pullback (pullback.snd k g)).map
      (pushforwardBaseChangeHom p (pullback.snd p g)
        (pullback.fst p g) g pullback.condition M)) := by
  let b := pullback.fst k g
  let j := pullback.snd k g
  haveI : IsOpenImmersion a := MorphismProperty.of_isPullback H inferInstance
  haveI : IsOpenImmersion j := MorphismProperty.pullback_snd k g inferInstance
  haveI : IsIso (pushforwardBaseChangeHom p q a k H.w.symm M) :=
    pushforwardBaseChangeHom_isIso_of_open p q a k H M
  have hsource := (canonicalBaseChange_pasting_isIso_iff_second p q a k
    (pullback.snd q b) (pullback.fst q b) b H.w.symm pullback.condition M).mpr
      (hlocal b)
  let Houter : IsPullback (pullback.snd q b) (pullback.fst q b ≫ a) (b ≫ k) p :=
    (IsPullback.of_hasPullback q b).flip.paste_vert H
  have hdirect := (canonicalBaseChange_isIso_iff_chosen_pullback p
    (pullback.snd q b) (pullback.fst q b ≫ a) (b ≫ k) Houter M).mp hsource
  have hbase : b ≫ k = j ≫ g := pullback.condition
  have hdirect' := (chosenBaseChange_isIso_congr p hbase M).mp hdirect
  have htarget := (canonicalBaseChange_iterated_target_isIso_iff p g j M).mpr hdirect'
  haveI : IsOpenImmersion (pullback.fst (pullback.snd p g) j) :=
    MorphismProperty.pullback_fst (pullback.snd p g) j inferInstance
  haveI : IsIso (pushforwardBaseChangeHom (pullback.snd p g)
      (pullback.snd (pullback.snd p g) j) (pullback.fst (pullback.snd p g) j) j
      pullback.condition ((Scheme.Modules.pullback (pullback.fst p g)).obj M)) :=
    pushforwardBaseChangeHom_isIso_of_open (pullback.snd p g)
      (pullback.snd (pullback.snd p g) j) (pullback.fst (pullback.snd p g) j) j
      (IsPullback.of_hasPullback (pullback.snd p g) j).flip _
  exact (canonicalBaseChange_pasting_isIso_iff_pullback_first p
    (pullback.snd p g) (pullback.fst p g) g
    (pullback.snd (pullback.snd p g) j) (pullback.fst (pullback.snd p g) j) j
    pullback.condition pullback.condition M).mp htarget

/-- Canonical BC descends from any covering family of genuine cartesian
open neighborhoods with their actual module pullbacks. No affineness is needed
for this descent theorem and no desired global comparison is supplied. -/
theorem canonicalBaseChange_isIso_of_cartesian_open_cover
    {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
    {ι : Type v} (V Y : ι → Scheme.{u})
    (k : ∀ i, V i ⟶ S) (q : ∀ i, Y i ⟶ V i) (a : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (k i)]
    (H : ∀ i, IsPullback (q i) (a i) (k i) p)
    (hcover : (⨆ i, (k i).opensRange) = ⊤)
    (hlocal : ∀ i {B : Scheme.{u}} (b : B ⟶ V i),
      IsIso (pushforwardBaseChangeHom (q i) (pullback.snd (q i) b)
        (pullback.fst (q i) b) b pullback.condition
        ((Scheme.Modules.pullback (a i)).obj M)))
    {T : Scheme.{u}} (g : T ⟶ S) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
      (pullback.fst p g) g pullback.condition M) := by
  letI : ∀ i, IsOpenImmersion (pullback.snd (k i) g) := fun i =>
    MorphismProperty.pullback_snd (k i) g inferInstance
  apply moduleHom_isIso_of_open_immersion_pullbacks _
    (fun i => pullback (k i) g) (fun i => pullback.snd (k i) g)
  · simp only [Scheme.Hom.opensRange_pullbackSnd]
    exact g.iSup_preimage_eq_top hcover
  · intro i
    exact canonicalBaseChange_open_immersion_pullback_isIso p g M
      (q i) (a i) (k i) (H i) (hlocal i)

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_of_cartesian_open_cover
