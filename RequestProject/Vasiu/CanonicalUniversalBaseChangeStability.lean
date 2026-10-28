import RequestProject.Vasiu.CanonicalCartesianRealizationIso
import RequestProject.Vasiu.CanonicalBaseChangePastingIso

/-! Universal invertibility of the actual canonical pushforward comparison
is stable under arbitrary base change. No flatness assumption is imposed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem canonicalBaseChange_isIso_after_arbitrary_baseChange
    {X S T : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
    (hM : ∀ {B : Scheme.{u}} (b : B ⟶ S),
      IsIso (pushforwardBaseChangeHom p (pullback.snd p b)
        (pullback.fst p b) b pullback.condition M))
    (g : T ⟶ S) {B : Scheme.{u}} (b : B ⟶ T) :
    IsIso (pushforwardBaseChangeHom (pullback.snd p g)
      (pullback.snd (pullback.snd p g) b)
      (pullback.fst (pullback.snd p g) b) b pullback.condition
      ((Scheme.Modules.pullback (pullback.fst p g)).obj M)) := by
  letI : IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
    (pullback.fst p g) g pullback.condition M) := hM g
  let H : IsPullback (pullback.snd (pullback.snd p g) b)
      (pullback.fst (pullback.snd p g) b ≫ pullback.fst p g) (b ≫ g) p :=
    (IsPullback.of_hasPullback (pullback.snd p g) b).flip.paste_vert
      (IsPullback.of_hasPullback p g).flip
  have hout := (canonicalBaseChange_isIso_iff_chosen_pullback p
    (pullback.snd (pullback.snd p g) b)
    (pullback.fst (pullback.snd p g) b ≫ pullback.fst p g)
    (b ≫ g) H M).mpr (hM (b ≫ g))
  exact (canonicalBaseChange_pasting_isIso_iff_second p
    (pullback.snd p g) (pullback.fst p g) g
    (pullback.snd (pullback.snd p g) b)
    (pullback.fst (pullback.snd p g) b) b
    pullback.condition pullback.condition M).mp hout

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_after_arbitrary_baseChange
