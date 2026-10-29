import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison
import RequestProject.Vasiu.ComplexUniformizationLevelCastReadback

/-! Exact representative readbacks through the original production-level
normalization and native arithmetic base point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveShimura ModularCurveLiteralSemantics StandardModularPeriodUniformization

 theorem fineLevelThreeComplexUniformization_mk
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (a : ComplexUniformizationPairs) :
    ((fineLevelThreeComplexUniformization p hp hp5).equiv
      (Quotient.mk (complexUniformizationSetoid
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)).subgroup) a)).val =
    (actualPrincipalThreeComplexUniformization.equiv
      (Quotient.mk (complexUniformizationSetoid
        (generalLinearTwoFiniteAdelePrincipalLevel 3)) a)).val :=
  CanonicalShimuraModel.complexUniformization_levelCast_mk
    (standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal p hp
      (ModularPrincipalLevelIndex.three p hp hp5)) actualPrincipalThreeComplexUniformization a

 theorem fixedGenericAdelicAlgebraicUniformization_mk
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (a : ComplexUniformizationPairs) :
    ((fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv
      (Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5))) a)).val =
      Spec.map (CommRingCat.ofHom
        (adelicPeriodClassifyingMap a.1
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ a.2)).toRingHom) :=
  (fineLevelThreeComplexUniformization_mk p hp hp5 a).trans
    (actualPrincipalThreeComplexUniformization_apply
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3)) a))

end VasiuICM.StandardModularLevelThreeGenericScheme
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.fixedGenericAdelicAlgebraicUniformization_mk
