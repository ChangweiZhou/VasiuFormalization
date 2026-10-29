import RequestProject.Vasiu.ActualCoverUniformizationRepresentativeReadback
import RequestProject.Vasiu.ActualPrincipalThreeLevelNormalization
import RequestProject.Vasiu.ActualFixedGenericSigmaMap
import RequestProject.Vasiu.AdelicLevelCastTranslationReadback

/-! The concrete S square for the SAME arithmetic uniformization, after only
the proved equality of its conjugate level. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveShimura ModularCurveLiteralSemantics StandardModularPeriodUniformization

 theorem fixedGenericAdelicAlgebraicUniformization_swap
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) (x) :
    ((fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv
      (Eq.mp (congrArg (AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain)
        (actualModularCoverLevel_conjugate_swap p hp hp5))
        (adelicDoubleQuotientRightTranslate rationalGroup modularRationalHodgeDomain
          (standardModularCoverPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp hp5)) adelicSwapPoint.val x))).val =
      ((fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv x).val ≫
        fixedGenericSigmaMap p hp T := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rw [adelic_levelCast_rightTranslate_mk
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)) adelicSwapPoint.val
      (actualModularCoverLevel_conjugate_swap p hp hp5) a,
      fixedGenericAdelicAlgebraicUniformization_mk,
      fixedGenericAdelicAlgebraicUniformization_mk]
    change Spec.map (CommRingCat.ofHom
      (adelicPeriodClassifyingMap a.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (a.2*adelicSwapPoint.val))).toRingHom) = _
    rw [map_mul,adelicSwapPoint_matrix,adelicPeriodClassifyingMap_swap]
    change Spec.map (CommRingCat.ofHom
      ((adelicPeriodClassifyingMap a.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ a.2)).comp
        StandardModularDeckInvolution.sigmaAlg).toRingHom) =
      Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp]
    rfl

end VasiuICM.StandardModularLevelThreeGenericScheme
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.fixedGenericAdelicAlgebraicUniformization_swap
