import RequestProject.Vasiu.ActualPrincipalThreePeriodComparison
import RequestProject.Vasiu.StandardModularArithmeticGenericCarrier

/-! The fixed level-three scheme at the exact modular prime-to-p index.
The actual period classifier and its proved bijectivity construct the
complex-point uniformization. Arithmetic generic carrier definitions are
re-exported from their checked source rather than redeclared here.
This does not assert special-point reciprocity or arithmetic canonical descent.
The historical affine comparison helpers and their wider imports are preserved
as text provenance, not silently imported through the retired producer route.
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open CategoryTheory AlgebraicGeometry CanonicalShimuraModel
open StandardModularFineLevelThreeScheme ModularCurveShimura
open StandardModularPeriodUniformization ModularCurveLiteralSemantics

/-- The fixed fine level-three scheme has its actual complex uniformization
at the exact prime-to-p production index. -/
def fineLevelThreeComplexUniformization (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ComplexUniformization
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup
      StandardModularFineLevelThreeScheme.scheme := by
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
  exact actualPrincipalThreeComplexUniformization

variable (p : ℕ)

/-- The fixed generic scheme is the one carrying the proved complex
uniformization at the exact production index: its carrier is the carrier of
the fine level-three scheme, on which `fineLevelThreeComplexUniformization` is
constructed. -/
theorem fixedGenericShimuraVariety_carrier_hasComplexUniformization
    (hp' : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).carrier =
        StandardModularFineLevelThreeScheme.scheme.left ∧
      Nonempty (ComplexUniformization
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp'
          (ModularPrincipalLevelIndex.three p hp' hp5)).subgroup
        StandardModularFineLevelThreeScheme.scheme) :=
  ⟨rfl, ⟨fineLevelThreeComplexUniformization p hp' hp5⟩⟩


#print axioms fineLevelThreeComplexUniformization
#print axioms fixedGenericShimuraVariety_carrier_hasComplexUniformization
end VasiuICM.StandardModularLevelThreeGenericScheme
