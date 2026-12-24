import RequestProject.Vasiu.FullAdelicOriginalAwayNormalFormEquivariance
import RequestProject.Vasiu.OriginalShimuraTowerPeriodMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original Shimura-tower period map intertwines the independently
constructed native full away action with literal right translation. The inverse
parameter and identity-at-p full lift are explicit. No action by transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (hp5 : 5 ≤ p)

def originalAwayNativeRightParameter
    (h : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) : FiniteAdelicGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)).symm
    (awayMatrixFullLift p hp
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ h)⁻¹))

theorem originalShimuraTowerPeriodMap_away_equivariant
    (x : ComplexShimuraTowerPoints)
    (h : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :
    originalShimuraTowerPeriodMap p hp h3p x ≫
      (awayIndependentRationalFullRepresentedAction p hp hp5 h).asIso.hom.left =
    originalShimuraTowerPeriodMap p hp h3p
      (towerRightTranslate (originalAwayNativeRightParameter p hp h) x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change fullAdelicOriginalLimitPoint p hp h3p x.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) ≫ _ =
      fullAdelicOriginalLimitPoint p hp h3p x.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (x.2 * originalAwayNativeRightParameter p hp h))
    rw [map_mul]
    simp only [originalAwayNativeRightParameter, MulEquiv.apply_symm_apply]
    exact fullAdelicOriginalLimitPoint_fullRepresented p hp h3p hp5 x.1 _ h

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.originalShimuraTowerPeriodMap_away_equivariant
