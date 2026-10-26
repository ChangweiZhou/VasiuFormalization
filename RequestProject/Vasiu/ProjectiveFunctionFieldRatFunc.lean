import RequestProject.Vasiu.FiniteProjectiveChartFree
import RequestProject.Vasiu.ProjectiveOriginStalkParameter
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The actual projective-line generic stalk is the fraction field of the
literal zero-chart polynomial ring. No replacement generic field or assumed
coefficient comparison is used. K-linearity for p1Struct is not claimed here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

lemma zeroChart_nonempty (K : Type u) [Field K] :
    Nonempty (Proj.basicOpen (P1Grading K) (Xc 0)) :=
  ⟨⟨origin K,origin_mem_zeroChart K⟩⟩

def zeroChartPolynomialFunctionFieldMap (K : Type u) [Field K] :
    letI := p1_isIntegral K
    Polynomial K →+* (P1Proj K).functionField := by
  letI := p1_isIntegral K
  letI := zeroChart_nonempty K
  exact ((P1Proj K).germToFunctionField
    (Proj.basicOpen (P1Grading K) (Xc 0))).hom.comp
      (chartPolynomialRingEquiv K 0 1 (by decide)).toRingHom

theorem zeroChartPolynomialFunctionField_isFractionRing (K : Type u) [Field K] :
    letI := p1_isIntegral K
    letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
    IsFractionRing (Polynomial K) (P1Proj K).functionField := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc 0)
  letI : Nonempty U := zeroChart_nonempty K
  letI := functionField_isFractionRing_of_isAffineOpen (P1Proj K) U
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos)
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
    (S := (P1Proj K).functionField) (chartPolynomialRingEquiv K 0 1 (by decide)).symm).mp
      inferInstance

/-- Actual polynomial-algebra identification, retaining the generic germ of
X₁/X₀. It deliberately does not silently identify a separate K action. -/
theorem exists_projectiveFunctionField_ratFuncEquiv (K : Type u) [Field K] :
    letI := p1_isIntegral K
    letI := zeroChart_nonempty K
    letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
    ∃ e : (P1Proj K).functionField ≃ₐ[Polynomial K] RatFunc K,
      (∀ p,e (zeroChartPolynomialFunctionFieldMap K p) = algebraMap (Polynomial K) (RatFunc K) p) ∧
      e ((P1Proj K).germToFunctionField (Proj.basicOpen (P1Grading K) (Xc 0))
        (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))) = RatFunc.X := by
  letI := p1_isIntegral K
  letI := zeroChart_nonempty K
  letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
  letI := zeroChartPolynomialFunctionField_isFractionRing K
  let e := IsLocalization.algEquiv (nonZeroDivisors (Polynomial K))
    (P1Proj K).functionField (RatFunc K)
  refine ⟨e,fun p => e.commutes p,?_⟩
  have hX : chartPolynomialRingEquiv K 0 1 (by decide) Polynomial.X =
      Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1) := by
    change Proj.awayToSection _ _ ((chartEquiv (R := K) 0 1 (by decide)).symm Polynomial.X) = _
    congr 1
    apply (chartEquiv (R := K) 0 1 (by decide)).injective
    rw [RingEquiv.apply_symm_apply,chartEquiv_chartVar]
  have hc := e.commutes Polynomial.X
  change e ((P1Proj K).germToFunctionField _
    (chartPolynomialRingEquiv K 0 1 (by decide) Polynomial.X)) = _ at hc
  rw [hX,RatFunc.algebraMap_X] at hc
  exact hc

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.zeroChartPolynomialFunctionField_isFractionRing
#print axioms VasiuICM.ProjectiveLine.exists_projectiveFunctionField_ratFuncEquiv
