import RequestProject.Vasiu.ResidualPeriodClassifierIntegralMatrix
import RequestProject.Vasiu.PeriodIntegralMatrixHodgeAction

/-! Faithfulness of actual residual marked classifiers: the produced integral
Hodge action carries the source marking to the target marking modulo three. -/
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularRationalHodgeStabilizer

 theorem exists_integral_hodge_action_of_residual_classifier_eq
    (J K : HodgeDomain) (g h : ResidualLevelThreeBasis)
    (he : residualPeriodClassifyingMap J g = residualPeriodClassifyingMap K h) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A * g = h ∧
      rationalConjugateHodgePoint (integralMatrixPoint A) J = K := by
  obtain ⟨C,A,hC,h0,h1,hmod⟩ :=
    exists_integralMatrix_of_residualPeriodClassifyingMap_eq J K g h he
  exact ⟨A,hmod,PeriodIntegralMatrixHodgeAction.hodge_action_of_period_columns
    J K A (C.u : ℂ) h0 h1⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_integral_hodge_action_of_residual_classifier_eq
