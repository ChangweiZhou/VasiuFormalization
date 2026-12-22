import RequestProject.Vasiu.ModularGenericMapPackageCore
import RequestProject.Vasiu.PrincipalThreeAdjointArithmeticUniformization
import RequestProject.Vasiu.ActualAdjointLiteralDatumReadback

/-! Exact-principal-three generic presentation with an actual original
Deligne-Hom quotient and a proved arithmetic projection square. This adds no
healthy-regular EP, source construction, reciprocity, or all-level semantics. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularGenericMapPackageCore
open CategoryTheory AlgebraicGeometry
open GL2Adjoint ModularCurveShimura ModularCurveLiteralSemantics
open StandardModularLevelThreeGenericScheme StandardModularExactGenericObjects

/-- Unlike the historic sigma package, the exact finite-level contract asks
for the actual projection compatibility rather than a mandatory non-isomorphism. -/
structure PrincipalThreeGenericPresentation (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    extends ModularGenericMapPackage p hp where
  coverUniformization : AlgebraicComplexUniformization
    (AdelicDoubleQuotient gl2 modularRationalHodgeDomain
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5))) coverObject
  adjointUniformization : AlgebraicComplexUniformization
    (AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5))) adjointObject
  uniformization_basePoint_eq : adjointUniformization.basePoint = coverUniformization.basePoint
  projection_commutes : ∀ q,
    (coverUniformization.equiv q).val ≫ coverToAdjoint =
      (adjointUniformization.equiv (actualCoverToAdjointHomQuotient p hp hp5 q)).val

/-- All geometric and analytic fields at the exact finite index are produced;
no abstract comparison bijection or commuting-square premise is supplied. -/
def principalThreeGenericPresentation (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrincipalThreeGenericPresentation p hp hp5 where
  toModularGenericMapPackage := principalThreeGenericMapPackage p hp hp5
  coverUniformization := fixedGenericAdelicAlgebraicUniformization p hp hp5
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)
  adjointUniformization := principalThreeAdjointAlgebraicUniformization p hp hp5
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)
  uniformization_basePoint_eq := rfl
  projection_commutes q := by
    change ((fixedGenericAdelicAlgebraicUniformization p hp hp5
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).equiv q).val ≫ 𝟙 _ =
      ((principalThreeAdjointAlgebraicUniformization p hp hp5
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).equiv
        (actualCoverToAdjointHomQuotient p hp hp5 q)).val
    rw [Category.comp_id]
    exact (principalThreeAdjointAlgebraicUniformization_projection_val p hp hp5 _ q).symm

@[simp] theorem principalThreeGenericPresentation_adjointObject
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (principalThreeGenericPresentation p hp hp5).adjointObject = coverGenericObject p hp := rfl

@[simp] theorem principalThreeGenericPresentation_coverToAdjoint
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (principalThreeGenericPresentation p hp hp5).coverToAdjoint =
      𝟙 (coverGenericObject p hp).carrier := rfl

#print axioms principalThreeGenericPresentation
#print axioms PrincipalThreeGenericPresentation.projection_commutes
#print axioms principalThreeGenericPresentation_adjointObject
end VasiuICM.StandardModularGenericMapPackageCore
