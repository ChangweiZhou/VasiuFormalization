--  Arbitrary cartesian realization, not just
-- chosen iterated pullbacks. Both projections are supplied by the native iso.
import RequestProject.Vasiu.CanonicalRealizationIso

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem canonicalBaseChange_isIso_iff_chosen_pullback
    {X S Y T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (f : Y ⟶ X) (g : T ⟶ S) (H : IsPullback q f g p) (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p q f g H.w.symm M) ↔
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g)
      (pullback.fst p g) g pullback.condition M) := by
  exact canonicalBaseChange_isIso_iff_realization_iso_of_projections
    p (pullback.snd p g) (pullback.fst p g) g pullback.condition
    q H.flip.isoPullback H.flip.isoPullback_hom_snd
    f H.flip.isoPullback_hom_fst H.w.symm M

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_iff_chosen_pullback
