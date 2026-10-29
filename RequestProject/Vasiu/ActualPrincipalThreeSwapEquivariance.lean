import RequestProject.Vasiu.ActualPrincipalThreePeriodComparison
import RequestProject.Vasiu.StandardModularAdelicPeriodSwap

/-! The actual complex-point comparison intertwines right translation by S
with the literal coordinate involution. This is not the legacy D action;
that action requires the separately proved T-inverse re-marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFineLevelThreeScheme

 theorem actualPrincipalThreeComplexUniformization_swap
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    (actualPrincipalThreeComplexUniformization.equiv (principalThreePeriodSwap x)).val =
      (actualPrincipalThreeComplexUniformization.equiv x).val ≫
        Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom) := by
  rw [actualPrincipalThreeComplexUniformization_apply,
    actualPrincipalThreeComplexUniformization_apply,principalThreePeriodClassifyingMap_swap]
  rw [←Spec.map_comp]
  rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeComplexUniformization_swap
