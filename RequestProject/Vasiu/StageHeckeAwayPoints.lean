import RequestProject.Vasiu.StageHeckeAway
import RequestProject.Vasiu.FullAdelicOriginalFinitePeriodPoint

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! The away Hecke map of finite stages realizes right translation on complex points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (hp5 : 5 ≤ p)

include hp5 in
theorem stageHeckeAway_points (N N' : AwayRationalDrinfeldIndex p)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (T : Spec ((awayIndependentRationalRingDiagram p).obj N) ⟶
        Spec ((awayIndependentRationalRingDiagram p).obj N'))
    (hT : awayIndependentRationalLimitProjection p N ≫ T =
        fullMap p hp h ≫ awayIndependentRationalLimitProjection p N')
    (J : HodgeDomain) (x : FiniteAdeleMatrixGL2) :
    fullAdelicOriginalStagePoint p hp h3p N J x ≫ T =
      fullAdelicOriginalStagePoint p hp h3p N' J (x * awayMatrixFullLift p hp h⁻¹) := by
  unfold fullAdelicOriginalStagePoint
  rw [Category.assoc, hT, ← Category.assoc]
  have he := fullAdelicOriginalLimitPoint_fullMatrix p hp h3p hp5 J x h
  rw [awayIndependentRationalFullMatrixAction_hom] at he
  exact congrArg (· ≫ awayIndependentRationalLimitProjection p N') he

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.stageHeckeAway_points
