import RequestProject.Vasiu.ProjectiveFunctionFieldScalarCompatibility
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The polynomial differential embeds into its actual fraction-field
differential. Injectivity follows from native differential localization and
the polynomial differential basis, not from a supplied injectivity premise. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem polynomial_genericDifferential_injective
    (K : Type u) (E : Type v) [Field K] [Field E]
    [Algebra K E] [Algebra (Polynomial K) E] [IsScalarTower K (Polynomial K) E]
    [IsFractionRing (Polynomial K) E] :
    Function.Injective (KaehlerDifferential.map K K (Polynomial K) E) := by
  let f := KaehlerDifferential.map K K (Polynomial K) E
  letI : IsLocalizedModule (nonZeroDivisors (Polynomial K)) f :=
    KaehlerDifferential.isLocalizedModule_map K (Polynomial K) E (nonZeroDivisors (Polynomial K))
  intro ω η h
  obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq
    (S := nonZeroDivisors (Polynomial K)) (f := f) h
  change (c : Polynomial K) • ω = (c : Polynomial K) • η at hc
  apply (KaehlerDifferential.polynomialEquiv K).injective
  have hp := congrArg (KaehlerDifferential.polynomialEquiv K) hc
  rw [map_smul,map_smul] at hp
  exact mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.property) hp

namespace ProjectiveLine

theorem zeroChartPolynomialFunctionField_scalarTower (K : Type u) [Field K] :
    letI := p1_isIntegral K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
    IsScalarTower K (Polynomial K) (P1Proj K).functionField := by
  letI := p1_isIntegral K
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (zeroChartPolynomialFunctionField_comp_C K).symm

/-- Immediate attachment to the original P¹ generic stalk and ORIGINAL
structural K action. No alternate function field or coefficient action. -/
theorem zeroChart_genericDifferential_injective (K : Type u) [Field K] :
    letI := p1_isIntegral K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
    letI := zeroChartPolynomialFunctionField_scalarTower K
    Function.Injective (KaehlerDifferential.map K K (Polynomial K) (P1Proj K).functionField) := by
  letI := p1_isIntegral K
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
  letI := zeroChartPolynomialFunctionField_scalarTower K
  letI := zeroChartPolynomialFunctionField_isFractionRing K
  exact polynomial_genericDifferential_injective K (P1Proj K).functionField

end ProjectiveLine
end VasiuICM
#print axioms VasiuICM.polynomial_genericDifferential_injective
#print axioms VasiuICM.ProjectiveLine.zeroChart_genericDifferential_injective
