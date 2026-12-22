import RequestProject.Vasiu.FullAdelicOriginalFinitePeriodPoint
import RequestProject.Vasiu.OriginalShimuraTowerPeriodMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal finite projections of the original tower period map agree with
the independently descended original principal-level maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

 theorem originalShimuraTowerPeriodMap_finite (i : AwayRationalDrinfeldIndex p)
    (x : ComplexShimuraTowerPoints) :
    originalShimuraTowerPeriodMap p hp h3p x ≫ awayIndependentRationalLimitProjection p i =
      principalOriginalStagePeriodMap p hp h3p i
        (towerToLevel (generalLinearTwoFiniteAdelePrincipalLevel i.val) x) := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

 theorem fullAdelicOriginalStagePoint_transition
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j)
    (J : HodgeDomain) (g : StandardModularFullLevelReduction.FiniteAdeleMatrixGL2) :
    fullAdelicOriginalStagePoint p hp h3p j J g ≫ awayIndependentRationalTransition p h =
      fullAdelicOriginalStagePoint p hp h3p i J g := by
  unfold fullAdelicOriginalStagePoint
  rw [Category.assoc,awayIndependentRationalLimitProjection_compat]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.originalShimuraTowerPeriodMap_finite
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalStagePoint_transition
