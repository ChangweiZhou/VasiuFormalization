import RequestProject.Reuse.OriginalPrescribedLimitAffineGenericExtension
import RequestProject.Reuse.AffineChartFlatGroundMap
import RequestProject.Reuse.AffineChartNormalStalkTransfer
import RequestProject.Reuse.FlatDomainStalkGenericExtensionGluing
import RequestProject.Reuse.FlatGenericExtensionGroundPreservation

/-! Scheme-level assembly on the ACTUAL affine cover and literal generic
pullback. All affine DVR leaves are supplied by the original full-limit theorem.
Overlap agreement is produced by flat generic density and reducedness, and the
original arithmetic ground square is recovered by the same uniqueness theorem.
No locally-Noetherian Y or healthy test-class hypothesis is substituted for
these explicitly stated stalk conditions. This is not a proof of healthiness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open LiteralGenericGluing
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of O)) [Flat fY]
variable (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O))
variable (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
variable (hnoeth : ∀ y : Y, IsNoetherianRing (Y.presheaf.stalk y))
variable (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
variable (u : pullback fY (arithmeticGenericMap O) ⟶ originalPrescribedDrinfeldLimitScheme O)
variable (hu : (u ≫ originalPrescribedDrinfeldLimitBase O) ≫
  Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))) =
    pullback.snd fY (arithmeticGenericMap O) ≫ arithmeticGenericMap O)

include h2 h3 hdom hnoeth hnormal hu in
theorem originalPrescribedLimit_affineCover_extension (i : Y.affineCover.I₀) :
    ∃ v : Y.affineCover.X i ⟶ originalPrescribedDrinfeldLimitScheme O,
      pullback.fst (Y.affineCover.f i ≫ fY) (arithmeticGenericMap O) ≫ v =
        mapOver (arithmeticGenericMap O) (Y.affineCover.f i ≫ fY)
          fY (Y.affineCover.f i) rfl ≫ u := by
  -- This is exactly the ring chosen by Scheme.affineCover, not a new cover.
  let A : CommRingCat := (Y.local_affine i).choose_spec.choose
  let j : Spec A ⟶ Y := Y.affineCover.f i
  letI : IsOpenImmersion j := by dsimp [j]; infer_instance
  letI : Algebra O A := (affineChartGroundHom fY A j).toAlgebra
  letI : Module.Flat O A := affineChartGroundAlgebra_flat fY A j
  let fA := Spec.map (CommRingCat.ofHom (algebraMap O A))
  have he : Spec.map (CommRingCat.ofHom (algebraMap O A)) = j ≫ fY :=
    affineChartGroundHom_spec fY A j
  let uA := mapOver (arithmeticGenericMap O) fA fY j he.symm ≫ u
  have hu' : u ≫ Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O)) =
      pullback.snd fY (arithmeticGenericMap O) ≫ arithmeticGenericMap O := by
    rw [originalPrescribedLimitGroundHom_spec, ← Category.assoc]
    exact hu
  have huA : uA ≫ Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O)) =
      pullback.snd fA (arithmeticGenericMap O) ≫ arithmeticGenericMap O := by
    dsimp only [uA]
    rw [Category.assoc, hu', mapOver_snd_assoc]
  obtain ⟨v,hv⟩ := originalPrescribedLimit_exists_affine_generic_extension O A h2 h3
    (fun m _ => affineChart_localization_domain A j hdom ⟨m,inferInstance⟩)
    (fun m _ => affineChart_localization_noetherian A j hnoeth ⟨m,inferInstance⟩)
    (fun m _ => affineChart_localization_integrallyClosed A j hnormal ⟨m,inferInstance⟩)
    uA huA
  refine ⟨v, ?_⟩
  change pullback.fst fA (arithmeticGenericMap O) ≫ v =
    mapOver (arithmeticGenericMap O) fA fY j he.symm ≫ u at hv
  have transfer : ∀ (f : Spec A ⟶ Spec (CommRingCat.of O)) (h : j ≫ fY = f),
      (pullback.fst f (arithmeticGenericMap O) ≫ v =
        mapOver (arithmeticGenericMap O) f fY j h ≫ u) →
      pullback.fst (j ≫ fY) (arithmeticGenericMap O) ≫ v =
        mapOver (arithmeticGenericMap O) (j ≫ fY) fY j rfl ≫ u := by
    intro f h hh
    cases h
    exact hh
  exact transfer fA he.symm hv

include h2 h3 hdom hnoeth hnormal hu in
theorem originalPrescribedLimit_existsUnique_scheme_extension_of_normal_stalks :
    ∃! w : Y ⟶ originalPrescribedDrinfeldLimitScheme O,
      pullback.fst fY (arithmeticGenericMap O) ≫ w = u ∧
      (w ≫ originalPrescribedDrinfeldLimitBase O) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))) = fY := by
  classical
  letI : (originalPrescribedDrinfeldLimitScheme O).IsSeparated := by
    dsimp only [originalPrescribedDrinfeldLimitScheme]
    infer_instance
  choose v hv using originalPrescribedLimit_affineCover_extension
    O fY h2 h3 hdom hnoeth hnormal u hu
  obtain ⟨w,hw,hunique⟩ := existsUnique_extension_of_local_extensions
    fY hdom Y.affineCover u v hv
  have hground : (w ≫ originalPrescribedDrinfeldLimitBase O) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))) = fY := by
    have hh := flatGenericExtension_respects_ground fY hdom
      (originalPrescribedDrinfeldLimitBase O ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)))) u
      (by simpa only [Category.assoc] using! hu) w hw
    simpa only [Category.assoc] using! hh
  exact ⟨w, ⟨hw,hground⟩, fun w' hw' => hunique w' hw'.1⟩

end VasiuICM
#print axioms VasiuICM.originalPrescribedLimit_affineCover_extension
#print axioms VasiuICM.originalPrescribedLimit_existsUnique_scheme_extension_of_normal_stalks
