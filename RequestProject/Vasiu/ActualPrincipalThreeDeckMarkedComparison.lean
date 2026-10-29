import RequestProject.Vasiu.ActualPrincipalThreeSwapEquivariance
import RequestProject.Vasiu.StandardModularDeckMarkingTransport
import RequestProject.Vasiu.ComplexUniformizationReindex

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFineLevelThreeScheme

 def actualPrincipalThreeDeckMarkedUniformization :
    CanonicalShimuraModel.ComplexUniformization
      (generalLinearTwoFiniteAdelePrincipalLevel 3) scheme :=
  actualPrincipalThreeComplexUniformization.reindex markingChangePrincipalEquiv

 theorem actualPrincipalThreeDeckMarkedUniformization_reindex
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    (actualPrincipalThreeDeckMarkedUniformization.equiv x).val =
      (actualPrincipalThreeComplexUniformization.equiv (markingChangePrincipalEquiv x)).val :=
  CanonicalShimuraModel.ComplexUniformization.reindex_apply_val _ _ _

 @[simp] theorem actualPrincipalThreeDeckMarkedUniformization_apply
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    (actualPrincipalThreeDeckMarkedUniformization.equiv x).val =
      Spec.map (CommRingCat.ofHom (reMarkedPrincipalThreeClassifyingMap x).toRingHom) :=
  (actualPrincipalThreeDeckMarkedUniformization_reindex x).trans
    (actualPrincipalThreeComplexUniformization_apply (markingChangePrincipalEquiv x))

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeDeckMarkedUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeDeckMarkedUniformization_apply
