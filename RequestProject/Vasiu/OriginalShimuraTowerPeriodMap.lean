import RequestProject.Vasiu.FullAdelicOriginalPeriodPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Descent of actual original limit period points on the ORIGINAL full
Shimura tower quotient. No new analytic quotient or transported action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularHodgePeriod
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

def originalShimuraTowerPeriodMap : ComplexShimuraTowerPoints →
    (Spec (CommRingCat.of ℂ) ⟶ awayIndependentRationalLimitScheme p) :=
  Quotient.lift (fun x => fullAdelicOriginalLimitPoint p hp h3p x.1
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2)) (by
      intro x y h
      obtain ⟨q,hJ,hg⟩ := h
      have hJy : y.1 = rationalConjugateHodgePoint q x.1 := Subtype.ext hJ
      let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (A := RationalFiniteAdeleRing)
      change fullAdelicOriginalLimitPoint p hp h3p x.1 (e x.2) =
        fullAdelicOriginalLimitPoint p hp h3p y.1 (e y.2)
      rw [hJy,hg,map_mul,rationalToFiniteAdeles_matrix]
      have hh := fullAdelicOriginalLimitPoint_rational_left p hp h3p x.1 (e x.2)
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q)
      rw [MulEquiv.symm_apply_apply] at hh
      exact hh.symm)

theorem originalShimuraTowerPeriodMap_mk (x : ComplexUniformizationPairs) :
    originalShimuraTowerPeriodMap p hp h3p (Quotient.mk fullComplexUniformizationSetoid x) =
    fullAdelicOriginalLimitPoint p hp h3p x.1
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) := rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.originalShimuraTowerPeriodMap
#print axioms VasiuICM.StandardModularPeriodUniformization.originalShimuraTowerPeriodMap_mk
