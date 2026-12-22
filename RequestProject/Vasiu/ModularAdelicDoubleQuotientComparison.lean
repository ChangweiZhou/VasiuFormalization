import RequestProject.Vasiu.FixedGenericArithmeticComplexUniformization
import RequestProject.Vasiu.StandardModularHodgePeriod

/-! Identification of the two actual modular double-quotient presentations.
The represented Hodge action and adelic coefficient map are constructed, not
supplied. This is a complex-point certificate, not a reciprocity theorem. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open ModularCurveShimura StandardModularHodgePeriod

/-- The represented modular conjugacy class with its actual rational action. -/
def modularRationalHodgeDomain : RationalHodgeDomain rationalGroup where
  carrier := HodgeDomain
  rationalPointAction := {
    smul := rationalConjugateHodgePoint
    one_smul := by
      intro J
      apply Subtype.ext
      change rationalToRealGL2 1 * J.val * (rationalToRealGL2 1)⁻¹ = J.val
      simp
    mul_smul := by
      intro q r J
      apply Subtype.ext
      change rationalToRealGL2 (q * r) * J.val * (rationalToRealGL2 (q * r))⁻¹ =
        rationalToRealGL2 q *
          (rationalToRealGL2 r * J.val * (rationalToRealGL2 r)⁻¹) *
          (rationalToRealGL2 q)⁻¹
      rw [map_mul, mul_inv_rev]
      group }

theorem modular_rationalPointToFiniteAdele :
    rationalPointToFiniteAdele rationalGroup = rationalToFiniteAdeles := by
  unfold rationalPointToFiniteAdele rationalToFiniteAdeles
  congr 1

/-- The generic relation and modular relation differ only by subtype equality
on the Hodge coordinate; both have exactly the same rational and right-level witnesses. -/
theorem modular_adelicEquivalent_iff
    (H : FiniteAdelicLevel rationalGroup) (x y : ComplexUniformizationPairs) :
    adelicEquivalent rationalGroup modularRationalHodgeDomain H x y ↔
      ComplexUniformizationRel H.subgroup x y := by
  constructor
  · rintro ⟨q, k, hJ, ha⟩
    refine ⟨q, k, ?_, ?_⟩
    · exact congrArg Subtype.val hJ
    · simpa only [modular_rationalPointToFiniteAdele] using! ha
  · rintro ⟨q, k, hJ, ha⟩
    refine ⟨q, k, ?_, ?_⟩
    · apply Subtype.ext
      exact hJ
    · simpa only [modular_rationalPointToFiniteAdele] using! ha

/-- Identity on representatives identifies the actual generic and modular
adelic quotients without a chosen comparison of point sets. -/
def modularAdelicDoubleQuotientEquiv (H : FiniteAdelicLevel rationalGroup) :
    AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain H ≃
      ComplexShimuraPoints H.subgroup where
  toFun x := Quotient.liftOn x
    (fun a => Quotient.mk (complexUniformizationSetoid H.subgroup) a)
    (fun a b h => Quotient.sound ((modular_adelicEquivalent_iff H a b).mp h))
  invFun x := Quotient.liftOn x
    (fun a => Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain H) a)
    (fun a b h => Quotient.sound ((modular_adelicEquivalent_iff H a b).mpr h))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

@[simp] theorem modularAdelicDoubleQuotientEquiv_mk
    (H : FiniteAdelicLevel rationalGroup) (a : ComplexUniformizationPairs) :
    modularAdelicDoubleQuotientEquiv H (Quotient.mk _ a) = Quotient.mk _ a := rfl

namespace StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics

/-- The actual generic double-quotient interface at the exact production index,
over the native arithmetic base point of the fixed generic scheme. -/
def fixedGenericAdelicAlgebraicUniformization (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    AlgebraicComplexUniformization
      (AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)))
      (fixedGenericShimuraVariety p hp T) where
  basePoint := fixedGenericComplexBasePoint p hp
  equiv := (modularAdelicDoubleQuotientEquiv _).trans
    (fixedGenericArithmeticComplexUniformization p hp hp5 T).equiv

end StandardModularLevelThreeGenericScheme
#print axioms modularRationalHodgeDomain
#print axioms modular_adelicEquivalent_iff
#print axioms modularAdelicDoubleQuotientEquiv
#print axioms StandardModularLevelThreeGenericScheme.fixedGenericAdelicAlgebraicUniformization
end VasiuICM
