import RequestProject.Vasiu.OriginalToThreePowerStage
import RequestProject.Vasiu.UniversalPrescribedAffineLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Restriction of the ORIGINAL full divisibility limit to actual prescribed
3-power bases. This is a map, NOT a cofinal identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalToThreePowerLimitCone : Cone (prescribedThreePowerDiagram R) where
  pt := originalPrescribedDrinfeldLimitScheme R
  π := NatTrans.ofOpSequence
    (fun r => originalPrescribedDrinfeldLimitProjection R (originalThreePowerIndex R r) ≫
      originalToThreePowerStage R r) (by
      intro r
      change (𝟙 _) ≫ (originalPrescribedDrinfeldLimitProjection R (originalThreePowerIndex R r) ≫
          originalToThreePowerStage R r) =
        (originalPrescribedDrinfeldLimitProjection R (originalThreePowerIndex R (r+1)) ≫
          originalToThreePowerStage R (r+1)) ≫
            prescribedThreePowerTransitionLE R (Nat.le_succ r)
      rw [Category.id_comp,prescribedThreePowerTransitionLE_succ,
        Category.assoc,← originalToThreePowerStage_transition,
        ← Category.assoc,originalPrescribedDrinfeldLimitProjection_compat R (originalThreePowerIndex_succ R r)])

def originalPrescribedToThreePowerLimit :
    originalPrescribedDrinfeldLimitScheme R ⟶ prescribedThreePowerLimitScheme R :=
  (prescribedThreePowerLimitCone_isLimit R).lift (originalToThreePowerLimitCone R)

@[reassoc] theorem originalPrescribedToThreePowerLimit_projection (r : ℕ) :
    originalPrescribedToThreePowerLimit R ≫ prescribedThreePowerLimitProjection R r =
      originalPrescribedDrinfeldLimitProjection R (originalThreePowerIndex R r) ≫
        originalToThreePowerStage R r := by
  simpa only [prescribedThreePowerLimitCone_projection, originalToThreePowerLimitCone,
    NatTrans.ofOpSequence_app] using! (prescribedThreePowerLimitCone_isLimit R).fac (originalToThreePowerLimitCone R) (op r)

@[reassoc] theorem originalPrescribedToThreePowerLimit_over :
    originalPrescribedToThreePowerLimit R ≫ prescribedThreePowerLimitBase R =
      originalPrescribedDrinfeldLimitBase R := by
  rw [prescribedThreePowerLimitBase,← Category.assoc,
    originalPrescribedToThreePowerLimit_projection,Category.assoc,
    originalToThreePowerStage_over,originalPrescribedDrinfeldLimitProjection_over]
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToThreePowerLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToThreePowerLimit_over
