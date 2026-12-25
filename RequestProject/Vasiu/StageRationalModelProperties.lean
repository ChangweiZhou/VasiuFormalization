import RequestProject.Vasiu.StageCanonicalHolomorphic
import RequestProject.Vasiu.OriginalStageArithmeticSmoothSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Affine

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! # Each finite stage is a smooth, separated, finite type scheme over `ℚ` -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

variable (p : ℕ)

theorem stageRationalScheme_hom (i : AwayRationalDrinfeldIndex p) :
    (stageRationalScheme p i).hom = originalStageArithmeticMap ℚ i.toRational := by
  change Spec.map _ = (awayIndependentRationalStage p i).baseMap ≫ _
  rw [OriginalPrescribedDrinfeldAlgebra.baseMap_eq_spec, ← Spec.map_comp]
  rfl

theorem stageRationalScheme_smooth (i : AwayRationalDrinfeldIndex p) :
    Smooth (stageRationalScheme p i).hom := by
  rw [stageRationalScheme_hom]
  exact originalStageArithmeticMap_smooth ℚ (isUnit_iff_ne_zero.mpr (by norm_num)) i.toRational

theorem stageRationalScheme_separated (i : AwayRationalDrinfeldIndex p) :
    IsSeparated (stageRationalScheme p i).hom := by
  change IsSeparated (Spec.map _); infer_instance

theorem stageRationalScheme_quasiCompact (i : AwayRationalDrinfeldIndex p) :
    QuasiCompact (stageRationalScheme p i).hom := by
  change QuasiCompact (Spec.map _); infer_instance

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.stageRationalScheme_smooth
