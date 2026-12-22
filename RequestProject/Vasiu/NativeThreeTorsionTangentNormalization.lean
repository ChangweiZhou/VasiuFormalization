import RequestProject.Vasiu.NativeAffineThreeTorsionDivision

/-! The actual tangent normalization at a native nonzero affine three-torsion
point. Its scaling unit is literally 1. No integrality of the tangent slope
or reduction condition is assumed in this field-level calculation.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeThreeTorsionTangentNormalization
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve K) {x y : K}
local instance tangentNormalizationDecidableEq : DecidableEq K := Classical.decEq K

lemma tangent_monic_relation (hP : W.toAffine.Nonsingular x y)
    (h3 : 3 • (Point.some _ _ hP) = 0) :
    (W.toAffine.slope x x y y) ^ 2 + W.a₁ * W.toAffine.slope x x y y -
      (W.a₂ + 3 * x) = 0 := by
  have hy := WeierstrassCubic.nativeAffineThreeTorsion_y_ne_negY W hP h3
  have hp := WeierstrassCubic.nativeAffineThreeTorsion_double_eq_neg W hP h3
  rw [Point.add_self_of_Y_ne hy, Point.neg_some, Point.some.injEq] at hp
  have hx := hp.1
  change W.toAffine.addX x x (W.toAffine.slope x x y y) = x at hx
  simp only [addX] at hx
  linear_combination hx

lemma tangent_cleared_relation (hP : W.toAffine.Nonsingular x y)
    (h3 : 3 • (Point.some _ _ hP) = 0) :
    W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  have hy := WeierstrassCubic.nativeAffineThreeTorsion_y_ne_negY W hP h3
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have he : 2 * y + W.a₁ * x + W.a₃ = y - W.toAffine.negY x y := by
    simp only [negY]
    ring
  rw [he, slope_of_Y_ne rfl hy]
  exact div_mul_cancel₀ _ hd

def tangentChange (x y : K) : VariableChange K :=
  ⟨1, x, W.toAffine.slope x x y y, y⟩

lemma tangentChange_u (x y : K) : (tangentChange W x y).u = 1 := rfl

lemma tangentChange_coefficients (hP : W.toAffine.Nonsingular x y)
    (h3 : 3 • (Point.some _ _ hP) = 0) :
    (tangentChange W x y • W).a₂ = 0 ∧
      (tangentChange W x y • W).a₄ = 0 ∧ (tangentChange W x y • W).a₆ = 0 := by
  have hm := tangent_monic_relation W hP h3
  have ht := tangent_cleared_relation W hP h3
  have he := (Affine.equation_iff x y).mp hP.1
  simp only [tangentChange, variableChange_a₂, variableChange_a₄, variableChange_a₆,
    Units.val_one, inv_one, one_pow, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hm
  · linear_combination -ht
  · linear_combination -he

lemma tangentChange_a₁ (x y : K) :
    (tangentChange W x y • W).a₁ = W.a₁ + 2 * W.toAffine.slope x x y y := by
  simp [tangentChange, variableChange_a₁]

lemma tangentChange_a₃ (x y : K) :
    (tangentChange W x y • W).a₃ = W.a₃ + x * W.a₁ + 2 * y := by
  simp [tangentChange, variableChange_a₃]

lemma tangentChange_discriminant (x y : K) :
    (tangentChange W x y • W).Δ = W.Δ := by
  simp [variableChange_Δ, tangentChange]

lemma tangentChange_cFour (x y : K) :
    (tangentChange W x y • W).c₄ = W.c₄ := by
  simp [variableChange_c₄, tangentChange]

end VasiuICM.NativeThreeTorsionTangentNormalization
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.tangent_monic_relation
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.tangentChange_coefficients
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.tangentChange_discriminant
