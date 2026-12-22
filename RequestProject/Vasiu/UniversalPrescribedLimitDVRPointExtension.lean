import RequestProject.Vasiu.UniversalPrescribedLimitIntegralCoefficient
import RequestProject.Vasiu.UniversalPrescribedLimitValuationLift

/-! Actual extension of an original over-ground fraction-field point of the
constructed prescribed-three-power inverse limit over a DVR with 2 and 3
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

theorem prescribedLimitPoint_exists_DVR_extension
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R0)
    (hground : (h ≫ prescribedThreePowerLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ prescribedThreePowerLimitScheme R0,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      (s ≫ prescribedThreePowerLimitBase R0) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) := by
  obtain ⟨psi,hgeneric,hpsi⟩ :=
    prescribedLimitPoint_exists_integralCoefficient R0 R K h2 h3 h hground
  let b := Spec.map (CommRingCat.ofHom psi.toRingHom)
  let s := prescribedLimitValuationExtension R0 R K b h hgeneric.symm
  refine ⟨s,prescribedLimitValuationExtension_generic R0 R K b h hgeneric.symm,?_⟩
  have hs : s ≫ prescribedThreePowerLimitBase R0 = b :=
    prescribedLimitValuationExtension_over R0 R K b h hgeneric.symm
  rw [hs]
  exact hpsi

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitPoint_exists_DVR_extension
