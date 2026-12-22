import RequestProject.Reuse.OriginalPrescribedLimitDVRRingHomExtension
import RequestProject.Reuse.FlatGroundNormalStalkDVRDescent
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Actual original full-limit affine extension from Noetherian normal DOMAIN
maximal stalks and flatness over the arithmetic ground domain. The DVR lifts
are produced by the original prescribed-limit point theorem, not supplied as
hypotheses. No Noetherian hypothesis on A or global normal-EP theorem is used. -/
noncomputable section
namespace VasiuICM
open StandardModularUniversalProjectiveCurve

/-- The map used by DVR intersection agrees with the canonical local-fraction
algebra map; no identification of distinct generic fields is imposed. -/
theorem atPrime_mapToFractionRing_eq_algebraMap
    (L : Type) [CommRing L] [IsDomain L] (q : Ideal L) [q.IsPrime] :
    (Localization.mapToFractionRing (FractionRing L) q.primeCompl
      (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors).toRingHom =
        algebraMap (Localization.AtPrime q) (FractionRing L) := by
  apply IsLocalization.ringHom_ext q.primeCompl
  ext x
  exact ((Localization.mapToFractionRing (FractionRing L) q.primeCompl
    (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors).commutes x).trans
      (IsScalarTower.algebraMap_apply L (Localization.AtPrime q) (FractionRing L) x)

variable (O A : Type) [CommRing O] [IsDomain O] [CommRing A]
  [Algebra O A] [Module.Flat O A]

theorem originalPrescribedLimit_existsUnique_affine_extension_of_normal_maximal_stalks
    (pi : O) (hpi : pi ≠ 0) (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O))
    (hdom : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hnoeth : ∀ (m : Ideal A) [m.IsMaximal], IsNoetherianRing (Localization.AtPrime m))
    (hnormal : ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m))
    (f : originalPrescribedDrinfeldLimitRing O →+*
      Localization.Away (algebraMap O A pi))
    (hf : f.comp (originalPrescribedLimitGroundHom O) =
      (algebraMap A (Localization.Away (algebraMap O A pi))).comp (algebraMap O A)) :
    ∃! g : originalPrescribedDrinfeldLimitRing O →+* A,
      (algebraMap A (Localization.Away (algebraMap O A pi))).comp g = f ∧
      g.comp (originalPrescribedLimitGroundHom O) = algebraMap O A := by
  have hdvr : ∀ (m : Ideal A) [m.IsMaximal],
      letI := hdom m
      ∀ q : Ideal (Localization.AtPrime m), ∀ hq : q.IsPrime,
      ∀ _ : @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq),
      ∃ g : originalPrescribedDrinfeldLimitRing O →+* Localization.AtPrime q,
        (Localization.mapToFractionRing (FractionRing (Localization.AtPrime m))
          q.primeCompl (Localization.AtPrime q)
          (@Ideal.primeCompl_le_nonZeroDivisors (Localization.AtPrime m) _ _ q hq)).toRingHom.comp g =
            (affineAwayToLocalFraction A (algebraMap O A pi) m
              (flatGround_atPrime_ne_zero O A pi hpi m)).comp f := by
    intro m hm
    letI := hdom m
    intro q hq hDVR
    letI := hq
    letI : IsDomain (Localization.AtPrime q) := IsLocalization.isDomain_of_local_atPrime hq
    letI := hDVR
    let L := Localization.AtPrime m
    let D := Localization.AtPrime q
    let K := FractionRing L
    -- These are the literal composite ground maps through A_m, not arbitrary
    -- algebra structures; their fraction map is the existing canonical one.
    -- Reuse the canonical localization scalar towers; do not install competing actions.
    letI : IsScalarTower O D K := IsScalarTower.of_algebraMap_eq fun o => by
      change algebraMap L K (algebraMap O L o) =
        algebraMap D K (algebraMap L D (algebraMap O L o))
      exact IsScalarTower.algebraMap_apply L D K _
    let j := affineAwayToLocalFraction A (algebraMap O A pi) m
      (flatGround_atPrime_ne_zero O A pi hpi m)
    have hjf : (j.comp f).comp (originalPrescribedLimitGroundHom O) =
        algebraMap O K := by
      ext o
      change j (f (originalPrescribedLimitGroundHom O o)) =
        algebraMap L K (algebraMap A L (algebraMap O A o))
      have hfo : f (originalPrescribedLimitGroundHom O o) =
          algebraMap A (Localization.Away (algebraMap O A pi)) (algebraMap O A o) :=
        RingHom.congr_fun hf o
      rw [hfo]
      exact affineAwayToLocalFraction_algebraMap A (algebraMap O A pi) m
        (flatGround_atPrime_ne_zero O A pi hpi m) (algebraMap O A o)
    obtain ⟨g,hg,_⟩ := originalPrescribedLimitRingHom_exists_DVR_extension O D K
      (by simpa only [map_ofNat] using! h2.map (algebraMap O D))
      (by simpa only [map_ofNat] using! h3.map (algebraMap O D)) (j.comp f) hjf
    refine ⟨g, ?_⟩
    rw [atPrime_mapToFractionRing_eq_algebraMap]
    exact hg
  obtain ⟨g,hg,hunique⟩ := flatGround_existsUnique_of_normal_maximal_stalk_dvr_lifts
    O A pi hpi hdom hnoeth hnormal f hdvr
  refine ⟨g, ⟨hg, ?_⟩, fun g' hg' => hunique g' hg'.1⟩
  ext o
  apply flatGround_away_injective O A pi hpi
  calc
    algebraMap A (Localization.Away (algebraMap O A pi))
        (g (originalPrescribedLimitGroundHom O o)) =
      f (originalPrescribedLimitGroundHom O o) := RingHom.congr_fun hg _
    _ = algebraMap A (Localization.Away (algebraMap O A pi)) (algebraMap O A o) :=
      RingHom.congr_fun hf o

end VasiuICM
#print axioms VasiuICM.atPrime_mapToFractionRing_eq_algebraMap
#print axioms VasiuICM.originalPrescribedLimit_existsUnique_affine_extension_of_normal_maximal_stalks
