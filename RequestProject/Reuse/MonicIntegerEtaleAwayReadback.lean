import RequestProject.Reuse.MonicIntegerEtaleRootMap
import RequestProject.Reuse.MonicIntegerRootMap

noncomputable section
namespace VasiuICM
open Polynomial

theorem standardEtaleAway_symm_root {A : Type*} [CommRing A] (P : StandardEtalePair A) :
    P.equivAwayAdjoinRoot.symm
      (algebraMap (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.root P.f)) = P.X := by
  have h : P.equivAwayAdjoinRoot P.X =
      algebraMap (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.root P.f) := by
    simp [StandardEtalePair.equivAwayAdjoinRoot]
  simpa only [AlgEquiv.symm_apply_apply] using! congrArg P.equivAwayAdjoinRoot.symm h.symm

variable (R : Type*) [CommRing R] (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))

-- Mathlib Dec 2026: the integer actions in the equivalence's type are taken by unification,
-- because instance search finds a different but equal integer action on the localization.
theorem monicIntegerEtaleRootMap_away_numerators :
    ((monicIntegerEtaleRootMap R F hF a ha hu).toRingHom.comp
      (@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (monicIntegerEtalePair F hF).equivAwayAdjoinRoot).symm.toRingHom).comp
        (algebraMap (AdjoinRoot F) (Localization.Away (AdjoinRoot.mk F F.derivative))) =
      monicIntegerRootMap R F a ha := by
  apply AdjoinRoot.ringHom_ext
  · ext n
    simp
  · change monicIntegerEtaleRootMap R F hF a ha hu
      ((@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (monicIntegerEtalePair F hF).equivAwayAdjoinRoot).symm
        (algebraMap (AdjoinRoot F) (Localization.Away (AdjoinRoot.mk F F.derivative)) (AdjoinRoot.root F))) = _
    have hr := standardEtaleAway_symm_root (monicIntegerEtalePair F hF)
    have hm := congrArg (monicIntegerEtaleRootMap R F hF a ha hu) hr
    exact hm.trans ((monicIntegerEtaleRootMap_root R F hF a ha hu).trans
      (monicIntegerRootMap_root R F a ha).symm)
end VasiuICM
#print axioms VasiuICM.standardEtaleAway_symm_root
#print axioms VasiuICM.monicIntegerEtaleRootMap_away_numerators
