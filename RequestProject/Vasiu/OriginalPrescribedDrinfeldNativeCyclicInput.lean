import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual finite-stage input at an original level j=d*(3*N). The native
curve and both sections are the named coefficient restriction of the SAME
original family. No model, full marking, or unit is supplied separately. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageNative_level_isUnit : IsUnit (j.val : D.carrier) := by
  have h := j.isUnit.map (algebraMap (CoordinateRing R) D.carrier)
  have hn : algebraMap (CoordinateRing R) D.carrier (j.val : CoordinateRing R) =
      (j.val : D.carrier) := map_natCast _ _
  exact hn ▸ h

theorem originalStageNative_cyclicUpper_isUnit (d N : ℕ) (hj : j.val = d*(3*N)) :
    IsUnit ((d*(3*N) : ℕ) : D.carrier) := by
  rw [← hj]
  exact originalStageNative_level_isUnit R D

theorem originalStageNative_cyclicUpper_basis (d N : ℕ) (hj : j.val = d*(3*N)) :
    (projectiveCommGroupScheme (originalStageNativeCurve R D)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (originalStageNativeFirst R D) (originalStageNativeSecond R D) := by
  rw [← hj]
  exact originalStageNative_isDrinfeldBasis R D

theorem originalStageNative_cyclicInput [IsNoetherianRing R]
    (d N : ℕ) (hj : j.val = d*(3*N)) :
    IsNoetherianRing D.carrier ∧ IsUnit ((d*(3*N) : ℕ) : D.carrier) ∧
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).IsDrinfeldBasisOver
        (d*(3*N)) (𝟙 _) (originalStageNativeFirst R D) (originalStageNativeSecond R D) :=
  ⟨originalPrescribedDrinfeldAlgebra_isNoetherian R D,
    originalStageNative_cyclicUpper_isUnit R D d N hj,
    originalStageNative_cyclicUpper_basis R D d N hj⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNative_level_isUnit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNative_cyclicUpper_basis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNative_cyclicInput
