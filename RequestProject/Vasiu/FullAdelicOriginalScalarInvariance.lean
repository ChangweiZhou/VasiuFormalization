import RequestProject.Vasiu.FullAdelicOriginalPeriodPoint
import RequestProject.Vasiu.ModularRationalScalarHodgeAction

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Rational central scalars preserve the SAME canonical original full-adelic
period point. This follows from actual rational descent and trivial scalar
Hodge conjugation, not from declaring a scalar action trivial. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction

 theorem originalPeriodFullRationalScalar_central (r : ℚˣ) :
    rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r) ∈
      Subgroup.center FiniteAdeleMatrixGL2 := by
  apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨algebraMap ℚ RationalFiniteAdeleRing (r : ℚ), ?_⟩
  apply Matrix.ext
  intro i j
  change (if i = j then algebraMap ℚ RationalFiniteAdeleRing (r : ℚ) else 0) =
    algebraMap ℚ RationalFiniteAdeleRing (if i = j then (r : ℚ) else 0)
  split_ifs <;> simp

 theorem fullAdelicOriginalLimitPoint_rationalScalar
    (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) (r : ℚˣ) :
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)) =
    fullAdelicOriginalLimitPoint p hp h3p J g := by
  have h := fullAdelicOriginalLimitPoint_rational_left p hp h3p J g
    (Matrix.GeneralLinearGroup.scalar (Fin 2) r)
  change fullAdelicOriginalLimitPoint p hp h3p
    (rationalConjugateHodgePoint (modularRationalScalarPoint r) J)
    (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)*g) = _ at h
  rw [modularRationalScalarPoint_conjugate] at h
  have hc := Subgroup.mem_center_iff.mp (originalPeriodFullRationalScalar_central r) g
  rw [hc]
  exact h
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_rationalScalar
