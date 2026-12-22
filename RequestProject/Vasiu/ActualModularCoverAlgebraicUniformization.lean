import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison
import RequestProject.Vasiu.StandardModularActualGenericBoundary

/-! The algebraic complex-uniformization interface for the exact cover branch
of the existing actual modular boundary. The branch uses the original smooth
 test-class tag; no healthy-regular identification or extension property is
asserted. This certificate is not special-point reciprocity or canonical descent. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularActualGenericBoundary
open ModularCurveLiteralSemantics ModularCurveShimura
open StandardModularExactGenericPackage StandardModularExactGenericObjects
open StandardModularLevelThreeGenericScheme

/-- Exact represented group, production level, cover datum and modular prime,
with the actual rational conjugation action on the modular Hodge domain. -/
def actualModularCoverComplexIndex (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    CanonicalModelComplexIndex boundary where
  group := rationalGroup
  level := standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp hp5)
  datum := .cover
  reflexPrime := basePrime p hp
  hodgeDomain := modularRationalHodgeDomain

/-- The existing boundary's literal cover readback, not a supplied identification. -/
theorem actualModularCoverComplexIndex_generic_readback
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (actualModularBoundary (exactModularGenericPackage p hp hp5)).genericShimuraVariety
      (actualModularCoverComplexIndex p hp hp5).group
      (actualModularCoverComplexIndex p hp hp5).level
      (actualModularCoverComplexIndex p hp hp5).datum
      (boundary.reflexField (actualModularCoverComplexIndex p hp hp5).datum)
      (actualModularCoverComplexIndex p hp hp5).reflexPrime =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) := by
  change (actualModularBoundary (exactModularGenericPackage p hp hp5)).genericShimuraVariety
    rationalGroup _ (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) = _
  rw [actualModularBoundary_cover]
  rfl

/-- A produced certificate for the exact existing boundary and exact analytic
index. Its quotient and arithmetic-point comparison are both constructed. -/
def actualModularCoverAlgebraicUniformization
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    CanonicalModelAlgebraicUniformization
      (actualModularBoundary (exactModularGenericPackage p hp hp5))
      (actualModularCoverComplexIndex p hp hp5) where
  uniformization := by
    rw [actualModularCoverComplexIndex_generic_readback]
    exact fixedGenericAdelicAlgebraicUniformization p hp hp5
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)

#print axioms actualModularCoverComplexIndex
#print axioms actualModularCoverComplexIndex_generic_readback
#print axioms actualModularCoverAlgebraicUniformization
end VasiuICM.StandardModularActualGenericBoundary
