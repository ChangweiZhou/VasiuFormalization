import RequestProject.Vasiu.HodgePeriodInjective
import RequestProject.Vasiu.StandardModularEllipticLattice
import RequestProject.Vasiu.PeriodLatticeHomothetyIntegralMatrix

/-! Actual Hodge action of the matrix whose columns express scaled source
periods in the target basis. No adjugate is needed in this direction. -/
noncomputable section
namespace VasiuICM.PeriodIntegralMatrixHodgeAction
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularRationalHodgeStabilizer StandardModularFullLevelReduction

 theorem hodge_action_of_period_columns
    (J K : HodgeDomain) (A : IntegralMatrixGL2) (s : ℂ)
    (h0 : (A 0 0 : ℂ)+(A 1 0 : ℂ)*period K = s)
    (h1 : (A 0 1 : ℂ)+(A 1 1 : ℂ)*period K = s*period J) :
    rationalConjugateHodgePoint (integralMatrixPoint A) J = K := by
  let H := rationalConjugateHodgePoint (integralMatrixPoint A) J
  have hp := period_rational_conjugation (integralMatrixPoint A) J
  have hm := rationalToRealGL2_integralMatrixPoint A
  have hp' : period H = ((A 0 0 : ℂ)*period J-(A 0 1 : ℂ)) /
      ((A 1 1 : ℂ)-(A 1 0 : ℂ)*period J) := by
    simpa [H,hm,integralMatrixToReals] using! hp
  have hd : (A 1 1 : ℂ)-(A 1 0 : ℂ)*period J ≠ 0 := by
    intro h
    have hz : period H = 0 := by rw [hp',h]; simp
    exact period_im_ne_zero H (by simp [hz])
  apply StandardModularPeriodCoordinate.period_injective
  change period H = period K
  rw [hp',div_eq_iff hd]
  linear_combination h0 * period J - h1

 theorem hodge_action_of_lattice_homothety
    (J K : HodgeDomain) (s : ℂ) (hs : s ≠ 0)
    (hmem : ∀w : ℂ, w ∈ (periodPair J).lattice ↔ s*w ∈ (periodPair K).lattice) :
    rationalConjugateHodgePoint
      (integralMatrixPoint (PeriodLatticeHomothetyIntegralMatrix.integralMatrix hs hmem)) J = K := by
  obtain ⟨h0,h1⟩ := PeriodLatticeHomothetyIntegralMatrix.integralMatrix_periods hs hmem
  apply hodge_action_of_period_columns J K _ s
  · simpa only [periodPair_ω₁,periodPair_ω₂,mul_one] using! h0
  · simpa only [periodPair_ω₁,periodPair_ω₂,mul_one] using! h1

end VasiuICM.PeriodIntegralMatrixHodgeAction
#print axioms VasiuICM.PeriodIntegralMatrixHodgeAction.hodge_action_of_lattice_homothety
