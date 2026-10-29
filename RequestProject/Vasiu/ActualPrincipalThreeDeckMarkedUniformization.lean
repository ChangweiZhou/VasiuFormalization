import RequestProject.Vasiu.ActualPrincipalThreeDeckMarkedComparison

/-! The legacy D action is aligned with the coordinate involution only after
changing the comparison by actual right T-inverse translation. This retains
the exact forward period map; no arithmetic reciprocity statement is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFineLevelThreeScheme

 theorem actualPrincipalThreeDeckMarkedUniformization_deck
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    (actualPrincipalThreeDeckMarkedUniformization.equiv (principalThreeDeckRightTranslate x)).val =
      (actualPrincipalThreeDeckMarkedUniformization.equiv x).val ≫
        Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom) := by
  rw [actualPrincipalThreeDeckMarkedUniformization_reindex,
    actualPrincipalThreeDeckMarkedUniformization_reindex]
  rw [markingChangePrincipalEquiv_deck]
  exact actualPrincipalThreeComplexUniformization_swap (markingChangePrincipalEquiv x)

 @[simp] theorem actualPrincipalThreeDeckMarkedUniformization_mk
    (x : ComplexUniformizationPairs) :
    (actualPrincipalThreeDeckMarkedUniformization.equiv
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3)) x)).val =
      (actualPrincipalThreeComplexUniformization.equiv
        (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3))
          (x.1,x.2*markingChangePoint.val⁻¹))).val := by
  rw [actualPrincipalThreeDeckMarkedUniformization_reindex]
  rw [markingChangePrincipalEquiv_mk]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeDeckMarkedUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeDeckMarkedUniformization_deck
