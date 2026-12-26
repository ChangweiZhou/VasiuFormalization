import RequestProject.Vasiu.ToricProductAdelicQuotient
import RequestProject.Vasiu.ActualModularCoverAlgebraicUniformization

set_option backward.isDefEq.respectTransparency false

/-! Actual toric-target algebraic uniformization: the analytic projection uses
the proved toric double-coset factorization, and the geometric projection is
the existing class-set codiagonal isomorphism over the arithmetic base. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularActualGenericBoundary
open ModularCurveLiteralSemantics StandardModularExactGenericPackage
open StandardModularExactGenericObjects StandardModularLevelThreeGenericScheme

/-- Complex points over a fixed arithmetic base point transport along an
actual scheme isomorphism over that base, retaining the literal morphisms. -/
def arithmeticComplexPointsEquivOfIso
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V W : GenericShimuraVariety E w) (e : W.carrier ≅ V.carrier)
    (he : e.hom ≫ V.structureMorphism = W.structureMorphism)
    (b : Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing) :
    V.ComplexPointsOver b ≃ W.ComplexPointsOver b where
  toFun x := ⟨x.val ≫ e.inv, by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
    exact x.property⟩
  invFun x := ⟨x.val ≫ e.hom, by
    rw [Category.assoc, he]
    exact x.property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- The existing target scheme has its actual target-group adelic quotient
uniformization; no cover quotient is silently substituted for the target. -/
def targetGenericAlgebraicUniformization :
    AlgebraicComplexUniformization
      (AdelicDoubleQuotient ModularCurveToricTarget.group ToricProductPointCoordinates.hodgeDomain
        (toricTargetPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)))
      (targetGenericObject p hp) where
  basePoint := fixedGenericComplexBasePoint p hp
  equiv := (ToricProductPointCoordinates.quotientProjectionEquiv p hp hp5).trans
    ((fixedGenericAdelicAlgebraicUniformization p hp hp5
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).equiv.trans
      (arithmeticComplexPointsEquivOfIso (coverGenericObject p hp) (targetGenericObject p hp)
        (StandardModularExactGenericObjects.targetToCoverIso p hp hp5)
        (targetToCoverHom_over p hp) (fixedGenericComplexBasePoint p hp)))

/-- The precise target analytic index retains its distinct represented group,
product level and datum. -/
def actualModularToricComplexIndex : CanonicalModelComplexIndex boundary where
  group := ModularCurveToricTarget.group
  level := toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp hp5)
  datum := .target
  reflexPrime := basePrime p hp
  hodgeDomain := ToricProductPointCoordinates.hodgeDomain

/-- Exact certificate for the target branch of the existing actual boundary. -/
def actualModularToricAlgebraicUniformization :
    CanonicalModelAlgebraicUniformization
      (actualModularBoundary (exactModularGenericPackage p hp hp5))
      (actualModularToricComplexIndex p hp hp5) where
  uniformization := by
    change AlgebraicComplexUniformization _
      ((actualModularBoundary (exactModularGenericPackage p hp hp5)).genericShimuraVariety
        ModularCurveToricTarget.group _ (.target)
        (boundary.reflexField (.adjoint)) (basePrime p hp))
    rw [actualModularBoundary_target]
    exact targetGenericAlgebraicUniformization p hp hp5

/-- On actual complex scheme points the target-to-cover morphism is exactly
the native adelic quotient projection followed by the existing cover classifier. -/
theorem targetGenericAlgebraicUniformization_projection (x) :
    ((targetGenericAlgebraicUniformization p hp hp5).equiv x).val ≫
        targetToCoverHom p hp =
      ((fixedGenericAdelicAlgebraicUniformization p hp hp5
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).equiv
        (ToricProductPointCoordinates.quotientProjectionEquiv p hp hp5 x)).val := by
  change (_ ≫ (StandardModularExactGenericObjects.targetToCoverIso p hp hp5).inv) ≫
    (StandardModularExactGenericObjects.targetToCoverIso p hp hp5).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

#print axioms arithmeticComplexPointsEquivOfIso
#print axioms targetGenericAlgebraicUniformization
#print axioms actualModularToricAlgebraicUniformization
#print axioms targetGenericAlgebraicUniformization_projection
end VasiuICM.StandardModularActualGenericBoundary
