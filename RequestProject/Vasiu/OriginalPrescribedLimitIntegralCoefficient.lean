import RequestProject.Vasiu.OriginalToThreePowerLimit
import RequestProject.Vasiu.UniversalPrescribedLimitIntegralCoefficient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Integral coefficients PRODUCED from the original full-limit point. The
actual restriction map supplies all 3-power bases to the checked good-reduction
argument; no good-reduction premise or cofinality assertion occurs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R0 R K : Type) [CommRing R0] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra R0 R] [Algebra R0 K] [IsScalarTower R0 R K]

theorem originalPrescribedLimitPoint_exists_integralCoefficient
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : Spec (.of K) ⟶ originalPrescribedDrinfeldLimitScheme R0)
    (hground : (h ≫ originalPrescribedDrinfeldLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K))) :
    ∃ psi : CoordinateRing R0 →ₐ[R0] R,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        Spec.map (CommRingCat.ofHom psi.toRingHom) = h ≫ originalPrescribedDrinfeldLimitBase R0 ∧
      Spec.map (CommRingCat.ofHom psi.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) := by
  let h3pow := h ≫ originalPrescribedToThreePowerLimit R0
  have hbase : h3pow ≫ prescribedThreePowerLimitBase R0 =
      h ≫ originalPrescribedDrinfeldLimitBase R0 := by
    dsimp only [h3pow]
    rw [Category.assoc,originalPrescribedToThreePowerLimit_over]
  have hground3 : (h3pow ≫ prescribedThreePowerLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K)) := by
    rw [hbase]
    exact hground
  obtain ⟨psi,hgeneric,hpsi⟩ :=
    prescribedLimitPoint_exists_integralCoefficient R0 R K h2 h3 h3pow hground3
  exact ⟨psi,hgeneric.trans hbase,hpsi⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitPoint_exists_integralCoefficient
