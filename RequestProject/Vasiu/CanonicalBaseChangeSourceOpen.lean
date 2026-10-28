-- Source-open descent for the actual canonical
-- BC morphism via two genuine iterated pullbacks and projection isomorphisms.
import RequestProject.Vasiu.CanonicalRealizationIso
import RequestProject.Vasiu.CanonicalBaseChangePastingIso
import RequestProject.Vasiu.ModuleHomIsoOfOpenPullbacks
import Mathlib.AlgebraicGeometry.Restrict

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

private theorem canonicalPullbackBaseChange_isIso_congr
    {X S T : Scheme.{u}} (p : X ⟶ S) {g g' : T ⟶ S} (h : g = g')
    (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
      (pullback.fst p g) g pullback.condition M) ↔
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g')
      (pullback.fst p g') g' pullback.condition M) := by
  subst g'
  rfl

/-- Local BC on the actual source-open basechanged family implies that the
original canonical map becomes an isomorphism on the corresponding target open. -/
theorem canonicalBaseChange_open_pullback_isIso_of_source_open
    {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : S.Opens)
    (hlocal : ∀ {B : Scheme.{u}} (b : B ⟶ U.toScheme),
      IsIso (pushforwardBaseChangeHom (pullback.snd p U.ι)
        (pullback.snd (pullback.snd p U.ι) b)
        (pullback.fst (pullback.snd p U.ι) b) b pullback.condition
        ((Scheme.Modules.pullback (pullback.fst p U.ι)).obj M))) :
    IsIso ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).map
      (pushforwardBaseChangeHom p (pullback.snd p g)
        (pullback.fst p g) g pullback.condition M)) := by
  let b := g ∣_ U
  let j := (g ⁻¹ᵁ U).ι
  haveI : IsOpenImmersion (pullback.fst p U.ι) :=
    MorphismProperty.pullback_fst p U.ι inferInstance
  haveI : IsIso (pushforwardBaseChangeHom p (pullback.snd p U.ι)
      (pullback.fst p U.ι) U.ι pullback.condition M) :=
    pushforwardBaseChangeHom_isIso_of_open p (pullback.snd p U.ι)
      (pullback.fst p U.ι) U.ι (IsPullback.of_hasPullback p U.ι).flip M
  have hsource := (canonicalBaseChange_pasting_isIso_iff_second p
    (pullback.snd p U.ι) (pullback.fst p U.ι) U.ι
    (pullback.snd (pullback.snd p U.ι) b)
    (pullback.fst (pullback.snd p U.ι) b) b
    pullback.condition pullback.condition M).mpr (hlocal b)
  have hdirect := (canonicalBaseChange_iterated_target_isIso_iff p U.ι b M).mp hsource
  have hbase : b ≫ U.ι = j ≫ g := morphismRestrict_ι g U
  have hdirect' := (canonicalPullbackBaseChange_isIso_congr p hbase M).mp hdirect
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

/-- Source-open locality of canonical BC, with ALL local hypotheses referring
to actual native basechanged families. No equality of different carriers occurs. -/
theorem canonicalBaseChange_isIso_of_source_open_cover
    {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
    {ι : Type v} (U : ι → S.Opens) (hcover : iSup U = ⊤)
    (hlocal : ∀ i {B : Scheme.{u}} (b : B ⟶ (U i).toScheme),
      IsIso (pushforwardBaseChangeHom (pullback.snd p (U i).ι)
        (pullback.snd (pullback.snd p (U i).ι) b)
        (pullback.fst (pullback.snd p (U i).ι) b) b pullback.condition
        ((Scheme.Modules.pullback (pullback.fst p (U i).ι)).obj M)))
    {T : Scheme.{u}} (g : T ⟶ S) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
      (pullback.fst p g) g pullback.condition M) := by
  apply moduleHom_isIso_of_open_pullbacks _ (fun i => g ⁻¹ᵁ U i)
  · exact g.iSup_preimage_eq_top hcover
  · intro i
    exact canonicalBaseChange_open_pullback_isIso_of_source_open p g M (U i) (hlocal i)

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_of_source_open_cover
