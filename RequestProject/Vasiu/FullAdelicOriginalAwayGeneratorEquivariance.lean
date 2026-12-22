import RequestProject.Vasiu.FullAdelicOriginalIntegralEquivariance
import RequestProject.Vasiu.FullAdelicOriginalPositiveEquivariance
import RequestProject.Vasiu.AwayFullLocalCorrection

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! True away embeddings, whose excluded-prime component is ONE. The full
rational diagonal is corrected by a proved full-integral restriction-kernel
factor; this distinction is retained in the actual period-point theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

theorem fullAdelicOriginalLimitPoint_awayIntegral
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (h : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫ awayIndependentRationalIntegralLimitMap p hp h =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*awayMatrixFullLift p hp (awayIntegralLevelMatrixHom p hp h⁻¹).val) := by
  let u := awayIntegralMatrixFullLift p hp (awayIntegralLevelMatrixHom p hp h⁻¹)
  have hu : fullIntegralRightNativeParameter p hp u = h := by
    unfold fullIntegralRightNativeParameter
    rw [awayIntegralMatrixFullLift_restrict]
    change ((awayIntegralLevelMatrixEquiv p hp).symm
      ((awayIntegralLevelMatrixEquiv p hp) h⁻¹))⁻¹ = h
    rw [MulEquiv.symm_apply_apply,inv_inv]
  have he := fullAdelicOriginalLimitPoint_integral p hp h3p J g u
  rw [hu] at he
  exact he

theorem fullAdelicOriginalLimitPoint_awayPositive
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      (awayIndependentRationalPositiveLimitIso p d hd hdp).hom =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*awayMatrixFullLift p hp
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (positiveRationalDiagonalUnit d hd))) := by
  obtain ⟨u,hu,hD⟩ := exists_awayFullPositiveCorrection p hp d hd hdp
  rw [fullAdelicOriginalLimitPoint_positive p hp h3p J g d hd hdp,hD,←mul_assoc]
  exact (fullAdelicOriginalLimitPoint_restrictionKernel p hp h3p J
    (g*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) u hu).symm
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_awayIntegral
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_awayPositive
