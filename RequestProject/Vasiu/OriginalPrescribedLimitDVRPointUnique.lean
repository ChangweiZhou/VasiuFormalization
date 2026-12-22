import RequestProject.Vasiu.OriginalPrescribedLimitDVRPointExtension
import RequestProject.Vasiu.AffineSpecGenericRestrictionInjective

/-! Unique extension of the original over-ground DVR fraction-field point
in the ACTUAL prescribed-level affine limit. No separate abstract tower or
higher-dimensional extension property is substituted for this target. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R0 R K : Type) [CommRing R0] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra R0 R] [Algebra R0 K] [IsScalarTower R0 R K]

theorem originalPrescribedLimitPoint_existsUnique_DVR_extension
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme R0)
    (hground : (h ≫ originalPrescribedDrinfeldLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K))) :
    ∃! s : Spec (CommRingCat.of R) ⟶ originalPrescribedDrinfeldLimitScheme R0,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      (s ≫ originalPrescribedDrinfeldLimitBase R0) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) := by
  obtain ⟨s,hs⟩ := originalPrescribedLimitPoint_exists_DVR_extension R0 R K h2 h3 h hground
  refine ⟨s,hs,?_⟩
  intro t ht
  exact affineSpecMorphism_eq_of_fractionRestriction R K t s (ht.1.trans hs.1.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitPoint_existsUnique_DVR_extension
