import RequestProject.Reuse.OriginalPrescribedLimitNormalMaxStalkAffineExtension
import RequestProject.Reuse.DVRGenericAffineAwayIso

/-! Actual affine generic-fibre extension for the ORIGINAL full scheme. The
canonical Away presentation carries both original structural legs; the only
DVR leaves used are the original point-extension theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (O A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [Algebra O A] [Module.Flat O A]

theorem originalPrescribedLimit_exists_affine_generic_extension
    (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O))
    (hdom : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hnoeth : ∀ (m : Ideal A) [m.IsMaximal], IsNoetherianRing (Localization.AtPrime m))
    (hnormal : ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m))
    (u : pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ⟶
        originalPrescribedDrinfeldLimitScheme O)
    (hu : u ≫ Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O)) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap O A)))
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
    ∃ v : Spec (CommRingCat.of A) ⟶ originalPrescribedDrinfeldLimitScheme O,
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap O A)))
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫ v = u := by
  obtain ⟨pi,hpi⟩ := IsDiscreteValuationRing.exists_irreducible O
  let e := dvrGenericAffineAwayIso O A pi hpi
  let f := (Spec.preimage (e.inv ≫ u)).hom
  have hfmap : Spec.map (CommRingCat.ofHom f) = e.inv ≫ u := Spec.map_preimage _
  have hf : f.comp (originalPrescribedLimitGroundHom O) =
      (algebraMap A (Localization.Away (algebraMap O A pi))).comp (algebraMap O A) := by
    have he : CommRingCat.ofHom (f.comp (originalPrescribedLimitGroundHom O)) =
        CommRingCat.ofHom ((algebraMap A (Localization.Away (algebraMap O A pi))).comp
          (algebraMap O A)) := by
      apply Spec.map_injective
      change Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O) ≫
        CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (algebraMap O A) ≫
          CommRingCat.ofHom (algebraMap A (Localization.Away (algebraMap O A pi))))
      rw [Spec.map_comp, Spec.map_comp, hfmap, Category.assoc, hu,
        ← pullback.condition, ← Category.assoc]
      dsimp only [e]
      rw [dvrGenericAffineAwayIso_inv_fst]
    exact congrArg CommRingCat.Hom.hom he
  obtain ⟨v,hv,_⟩ := originalPrescribedLimit_existsUnique_affine_extension_of_normal_maximal_stalks
    O A pi hpi.ne_zero h2 h3 hdom hnoeth hnormal f hf
  exact ⟨Spec.map (CommRingCat.ofHom v),
    dvrGenericAffine_extension_of_ringHom O A pi hpi
      (originalPrescribedDrinfeldLimitRing O) u v hv.1⟩

end VasiuICM
#print axioms VasiuICM.originalPrescribedLimit_exists_affine_generic_extension
