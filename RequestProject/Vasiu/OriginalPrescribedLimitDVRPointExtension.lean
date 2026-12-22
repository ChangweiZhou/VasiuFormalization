import RequestProject.Vasiu.OriginalPrescribedLimitIntegralCoefficient
import RequestProject.Vasiu.OriginalPrescribedLimitValuationLift

/-! Actual extension of an original over-ground fraction-field point of the
constructed ORIGINAL full divisibility inverse limit over a DVR with 2 and 3
invertible. The base map, good marked family, finite-stage lifts, and compatible
limit lift are ALL produced. This is not a higher-dimensional healthy-scheme
extension theorem and makes no identification with a separate abstract tower. -/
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

theorem originalPrescribedLimitPoint_exists_DVR_extension
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme R0)
    (hground : (h ≫ originalPrescribedDrinfeldLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ originalPrescribedDrinfeldLimitScheme R0,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      (s ≫ originalPrescribedDrinfeldLimitBase R0) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) := by
  obtain ⟨psi,hgeneric,hpsi⟩ :=
    originalPrescribedLimitPoint_exists_integralCoefficient R0 R K h2 h3 h hground
  let b := Spec.map (CommRingCat.ofHom psi.toRingHom)
  let s := originalPrescribedLimitValuationExtension R0 R K b h hgeneric.symm
  refine ⟨s,originalPrescribedLimitValuationExtension_generic R0 R K b h hgeneric.symm,?_⟩
  have hs : s ≫ originalPrescribedDrinfeldLimitBase R0 = b :=
    originalPrescribedLimitValuationExtension_over R0 R K b h hgeneric.symm
  rw [hs]
  exact hpsi

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitPoint_exists_DVR_extension
