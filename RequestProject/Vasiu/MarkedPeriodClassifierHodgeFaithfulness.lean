import RequestProject.Vasiu.MarkedPeriodClassifierIntegralMatrix
import RequestProject.Vasiu.PeriodIntegralMatrixHodgeAction

/-! Actual marked classifier equality forces an integral Hodge action whose
matrix is the identity modulo three. This is the standard-marking statement;
residual markings and adelic quotient descent are separate. -/
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularRationalHodgeStabilizer

 theorem exists_principal_three_hodge_action_of_classifier_eq
    (J K : HodgeDomain) (he : markedPeriodClassifyingMap J = markedPeriodClassifyingMap K) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A = 1 ∧
      rationalConjugateHodgePoint (integralMatrixPoint A) J = K := by
  obtain ⟨C,A,hC,h0,h1,hmod⟩ :=
    exists_integralMatrix_of_markedPeriodClassifyingMap_eq J K he
  exact ⟨A,hmod,PeriodIntegralMatrixHodgeAction.hodge_action_of_period_columns
    J K A (C.u : ℂ) h0 h1⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_principal_three_hodge_action_of_classifier_eq
