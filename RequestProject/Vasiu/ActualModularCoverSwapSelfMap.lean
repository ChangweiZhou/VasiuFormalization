import RequestProject.Vasiu.ActualFixedGenericSwapSquare
import RequestProject.Vasiu.AlgebraicUniformizationSelfMapTransport

/-! Concrete self-map and square for the existing boundary certificate. The
only transport is its already-proved literal generic-variety equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularActualGenericBoundary
open ModularCurveLiteralSemantics ModularCurveShimura StandardModularPeriodUniformization
open StandardModularExactGenericPackage StandardModularLevelThreeGenericScheme

 theorem actualModularCoverSwapSelfMap (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let I := actualModularCoverComplexIndex p hp hp5
    let B := actualModularBoundary (exactModularGenericPackage p hp hp5)
    let C := actualModularCoverAlgebraicUniformization p hp hp5
    let V := B.genericShimuraVariety I.group I.level I.datum
      (boundary.reflexField I.datum) I.reflexPrime
    ∃ f : V.carrier ⟶ V.carrier,
      f ≫ V.structureMorphism = V.structureMorphism ∧
      ∀ x, (C.uniformization.equiv
        (Eq.mp (congrArg (AdelicDoubleQuotient I.group I.hodgeDomain)
          (actualModularCoverLevel_conjugate_swap p hp hp5))
          (adelicDoubleQuotientRightTranslate I.group I.hodgeDomain I.level adelicSwapPoint.val x))).val =
        (C.uniformization.equiv x).val ≫ f := by
  exact algebraicUniformization_selfMap_transport
    (actualModularCoverComplexIndex_generic_readback p hp hp5)
    (fixedGenericAdelicAlgebraicUniformization p hp hp5
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))
    (fun x => Eq.mp (congrArg (AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain)
      (actualModularCoverLevel_conjugate_swap p hp hp5))
      (adelicDoubleQuotientRightTranslate rationalGroup modularRationalHodgeDomain
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)) adelicSwapPoint.val x))
    (fixedGenericSigmaMap p hp (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))
    (fixedGenericSigmaMap_over p hp (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))
    (fixedGenericAdelicAlgebraicUniformization_swap p hp hp5
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))

end VasiuICM.StandardModularActualGenericBoundary
#print axioms VasiuICM.StandardModularActualGenericBoundary.actualModularCoverSwapSelfMap
