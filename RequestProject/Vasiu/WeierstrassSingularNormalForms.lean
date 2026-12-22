import RequestProject.Vasiu.WeierstrassSingularShortNormalForms

/-! Native coordinate changes to singular cubic normal forms.
Only a field with 2 and 3 invertible is used. This classifies equations, not
minimal integral models or torsion specialization. The node need not split.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.WeierstrassSingularShortNormalForms
open WeierstrassCurve
variable {F : Type*} [Field F] [Invertible (2 : F)] [Invertible (3 : F)]

/-- The native short-normal-form coordinate change produces the literal cusp. -/
theorem exists_variableChange_cusp (W : WeierstrassCurve F)
    (hΔ : W.Δ = 0) (hc : W.c₄ = 0) :
    ∃ C : VariableChange F, C • W = cusp := by
  obtain ⟨C, hC⟩ := W.exists_variableChange_isShortNF
  letI := hC
  refine ⟨C, short_eq_cusp (C • W) (isUnit_of_invertible (2 : F)).ne_zero
    (isUnit_of_invertible (3 : F)).ne_zero ?_ ?_⟩
  · simp only [variableChange_Δ, hΔ, mul_zero]
  · simp only [variableChange_c₄, hc, mul_zero]

/-- Nonzero c4 distinguishes the explicit node `y²=x²(x+3r)`, r nonzero,
from the cusp, without assuming a square root of the tangent coefficient. -/
theorem exists_variableChange_node (W : WeierstrassCurve F)
    (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0) :
    ∃ (C : VariableChange F) (r : F), r ≠ 0 ∧ C • W = node r := by
  obtain ⟨C, hC⟩ := W.exists_variableChange_isShortNF
  letI := hC
  have hΔC : (C • W).Δ = 0 := by
    simp only [variableChange_Δ, hΔ, mul_zero]
  have hcC : (C • W).c₄ ≠ 0 := by
    rw [variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero 4 (by simp)) hc
  obtain ⟨r, hr, he⟩ := short_exists_node (C • W)
    (isUnit_of_invertible (2 : F)).ne_zero
    (isUnit_of_invertible (3 : F)).ne_zero hΔC hcC
  exact ⟨VariableChange.mk 1 r 0 0 * C, r, hr, by simpa only [mul_smul] using! he⟩

lemma cusp_origin_singular : ¬ (cusp (F := F)).toAffine.Nonsingular 0 0 := by
  simp [Affine.nonsingular_zero, cusp]

lemma node_origin_singular (r : F) : ¬ (node r).toAffine.Nonsingular 0 0 := by
  simp [Affine.nonsingular_zero, node]

end VasiuICM.WeierstrassSingularShortNormalForms
#print axioms VasiuICM.WeierstrassSingularShortNormalForms.exists_variableChange_cusp
#print axioms VasiuICM.WeierstrassSingularShortNormalForms.exists_variableChange_node
