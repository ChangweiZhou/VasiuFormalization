import RequestProject.Vasiu.StandardModularLevelThreeGenericScheme
import Mathlib.Data.Rat.Cast.Defs

/-! The actual fixed generic carrier's arithmetic complex-point triangle.
The test class is retained only as the original carrier's tag. No reciprocity,
canonical descent, or arbitrary model-boundary identification is asserted. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open CanonicalShimuraModel ModularCurveShimura ModularCurveLiteralSemantics

/-- Every morphism between these two affine spectra has the same rational
coefficient map. This is uniqueness of a ring homomorphism out of the rationals. -/
theorem complexToRationalBase_unique
    (f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℚ)) :
    f = complexToRationalBase := by
  have h : Scheme.Spec.preimage f = Scheme.Spec.preimage complexToRationalBase := by
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  simpa only [Scheme.Spec.map_preimage] using! congrArg Scheme.Spec.map h

/-- The arithmetic base point uses the native fraction-field coefficient map. -/
def fixedGenericComplexBasePoint (p : ℕ) (hp : p.Prime) :
    Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase ((basePrime p hp).localRing) :=
  complexToRationalBase ≫ ratToGenericBase p hp

/-- Both sides retain exactly the same scheme morphism; the arithmetic triangle
is the rational triangle followed by the actual generic-base structure map. -/
def fixedGenericArithmeticComplexPointsEquiv (p : ℕ) (hp : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    RationalComplexPoints StandardModularFineLevelThreeScheme.scheme ≃
      (fixedGenericShimuraVariety p hp T).ComplexPointsOver
        (fixedGenericComplexBasePoint p hp) where
  toFun x := ⟨x.1, by
    change x.1 ≫ (StandardModularFineLevelThreeScheme.scheme.hom ≫
      ratToGenericBase p hp) = complexToRationalBase ≫ ratToGenericBase p hp
    rw [← Category.assoc, x.2]⟩
  invFun x := ⟨x.1, complexToRationalBase_unique _⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

@[simp] theorem fixedGenericArithmeticComplexPointsEquiv_apply_val
    (p : ℕ) (hp : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (x : RationalComplexPoints StandardModularFineLevelThreeScheme.scheme) :
    (fixedGenericArithmeticComplexPointsEquiv p hp T x).val = x.val := rfl

/-- Actual uniformization at the exact production index, now over the actual
arithmetic generic base rather than merely over the rational spectrum. -/
def fixedGenericArithmeticComplexUniformization (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    AlgebraicComplexUniformization
      (ComplexShimuraPoints
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)).subgroup)
      (fixedGenericShimuraVariety p hp T) where
  basePoint := fixedGenericComplexBasePoint p hp
  equiv := (fineLevelThreeComplexUniformization p hp hp5).equiv.trans
    (fixedGenericArithmeticComplexPointsEquiv p hp T)

@[simp] theorem fixedGenericArithmeticComplexUniformization_apply_val
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) (x) :
    ((fixedGenericArithmeticComplexUniformization p hp hp5 T).equiv x).val =
      ((fineLevelThreeComplexUniformization p hp hp5).equiv x).val := rfl

#print axioms complexToRationalBase_unique
#print axioms fixedGenericArithmeticComplexPointsEquiv
#print axioms fixedGenericArithmeticComplexUniformization
#print axioms fixedGenericArithmeticComplexUniformization_apply_val
end VasiuICM.StandardModularLevelThreeGenericScheme
