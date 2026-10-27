import RequestProject.Vasiu.WholeChartTraceOverlapExpansion
import RequestProject.Vasiu.LaurentVectorResidue

/-! Exact zero/infinity normalization of the actual overlap expansion.
The minus and T⁻² factor are the literal differential transition dy=-x⁻²dx. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

 theorem targetOverlap_zero_trace_sum (K : Type u) [Field K]
    {ι : Type v} [Fintype ι] (p : ι → Polynomial K) (v : ι → LaurentPolynomial K) :
    (∑ k, v k * targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map
        (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op
        (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 (p k) •
          chartDifferentialGenerator K 0 1 zero_ne_one_fin2))) =
      dotProduct (polynomialVector p) v := by
  simp only [targetOverlap_zero_polynomial_form, dotProduct, polynomialVector]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

 theorem targetOverlap_one_trace_sum (K : Type u) [Field K]
    {ι : Type v} [Fintype ι] (p : ι → Polynomial K) (v : ι → LaurentPolynomial K) :
    (∑ k, v k * targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map
        (homOfLE (show targetOverlap K ≤ U₁ K from inf_le_right)).op
        (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 (p k) •
          chartDifferentialGenerator K 1 0 one_ne_zero_fin2))) =
      (-LaurentPolynomial.T (-2 : ℤ)) * dotProduct (inversePolynomialVector p) v := by
  simp only [targetOverlap_one_polynomial_form, dotProduct, inversePolynomialVector,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.targetOverlap_zero_trace_sum
#print axioms VasiuICM.ProjectiveLine.targetOverlap_one_trace_sum
