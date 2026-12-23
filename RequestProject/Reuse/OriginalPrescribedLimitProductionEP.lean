import RequestProject.Reuse.OriginalPrescribedLimitNormalStalkSchemeExtension
import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-! Consumer of the actual scheme extension theorem, with the independent
healthy-test inclusion explicitly retained. This does not define healthiness,
prove the inclusion, or assert membership of the full cover. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ICMGeometry StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

theorem originalPrescribedLimit_hasExtensionProperty_of_test_inclusion
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O))
    (T : HealthyRegularTestClass O)
    (hflat : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → Flat fY)
    (hdom : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hnoeth : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → ∀ y : Y, IsNoetherianRing (Y.presheaf.stalk y))
    (hnormal : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    HasExtensionProperty T (originalPrescribedDrinfeldLimitBase O ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)))) := by
  intro Y fY hY u hu
  letI : Flat fY := hflat fY hY
  let f := originalPrescribedDrinfeldLimitBase O ≫
    Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)))
  have hug : (u ≫ genericFibreProj f) ≫ f =
      genericFibreStruct fY ≫ genericInclusion O := by
    rw [Category.assoc, genericFibre_condition, ← Category.assoc, hu]
  obtain ⟨w, hw, huniq⟩ :=
    originalPrescribedLimit_existsUnique_scheme_extension_of_normal_stalks
      O fY h2 h3 (hdom fY hY) (hnoeth fY hY) (hnormal fY hY)
      (u ≫ genericFibreProj f) (by simpa only [Category.assoc] using! hug)
  have hwground : w ≫ f = fY := by simpa only [Category.assoc] using! hw.2
  refine ⟨⟨w, hwground⟩, ?_, ?_⟩
  · apply genericFibre_hom_ext
    · rw [genericFibreMap_proj]
      exact hw.1
    · rw [genericFibreMap_struct]
      exact hu.symm
  · intro w' hw'
    apply Subtype.ext
    apply huniq w'.1
    refine ⟨?_, ?_⟩
    · have hh := congrArg (fun a => a ≫ genericFibreProj f) hw'
      try dsimp only at hh
      rw [genericFibreMap_proj] at hh
      exact hh
    · simpa only [Category.assoc] using! w'.2
end VasiuICM
#print axioms VasiuICM.originalPrescribedLimit_hasExtensionProperty_of_test_inclusion
