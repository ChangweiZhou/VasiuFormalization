import RequestProject.Vasiu.NativeNodeSlopeParameterization

/-! Native affine addition on the actual node in its slope parameter.
Both the secant and tangent branches use the existing native group law.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeNodeSlopeParameterization
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassSingularShortNormalForms
variable {k : Type*} [Field k] (r : k) (h2 : (2 : k) ≠ 0)
local instance nodeSlopeAdditionDecidableEq : DecidableEq k := Classical.decEq k

include h2 in
lemma node_native_slope (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    (node r).toAffine.slope (t.val ^ 2 - 3 * r) (u.val ^ 2 - 3 * r)
      (t.val * (t.val ^ 2 - 3 * r)) (u.val * (u.val ^ 2 - 3 * r)) =
    (t.val ^ 2 + t.val * u.val + u.val ^ 2 - 3 * r) / (t.val + u.val) := by
  have ht0 : t.val ^ 2 - 3 * r ≠ 0 := sub_ne_zero.mpr t.property
  by_cases he : t.val = u.val
  · have ht : t.val ≠ 0 := by intro h; apply htu; simp [← he, h]
    have hy : t.val * (t.val ^ 2 - 3 * r) ≠
        (node r).toAffine.negY (u.val ^ 2 - 3 * r) (u.val * (u.val ^ 2 - 3 * r)) := by
      intro h
      simp only [node, toAffine, negY, zero_mul, sub_zero, ← he] at h
      have hz : 2 * t.val * (t.val ^ 2 - 3 * r) = 0 := by linear_combination h
      exact (mul_ne_zero (mul_ne_zero h2 ht) ht0) hz
    rw [slope_of_Y_ne (by rw [he]) hy]
    simp only [node, toAffine, negY, zero_mul, sub_zero, add_zero, ← he]
    field_simp [h2, ht, ht0] <;> ring
  · have hdiff : t.val ^ 2 - 3 * r ≠ u.val ^ 2 - 3 * r := by
      intro h
      have hz : (t.val - u.val) * (t.val + u.val) = 0 := by linear_combination h
      exact (mul_ne_zero (sub_ne_zero.mpr he) htu) hz
    have hden : t.val ^ 2 - u.val ^ 2 ≠ 0 := by
      intro h
      apply hdiff
      linear_combination h
    rw [slope_of_X_ne hdiff]
    rw [show (t.val ^ 2 - 3 * r) - (u.val ^ 2 - 3 * r) =
      t.val ^ 2 - u.val ^ 2 by ring]
    field_simp [hden, htu] <;> ring

private lemma additionSlope_valid (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    ((t.val * u.val + 3 * r) / (t.val + u.val)) ^ 2 ≠ 3 * r := by
  intro h
  field_simp [htu] at h
  have hz : (t.val ^ 2 - 3 * r) * (u.val ^ 2 - 3 * r) = 0 := by
    linear_combination h
  exact (mul_ne_zero (sub_ne_zero.mpr t.property) (sub_ne_zero.mpr u.property)) hz

def additionSlope (t u : Slope r) (htu : t.val + u.val ≠ 0) : Slope r :=
  ⟨(t.val * u.val + 3 * r) / (t.val + u.val), additionSlope_valid r t u htu⟩

lemma node_addX (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    (node r).toAffine.addX (t.val ^ 2 - 3 * r) (u.val ^ 2 - 3 * r)
      ((t.val ^ 2 + t.val * u.val + u.val ^ 2 - 3 * r) / (t.val + u.val)) =
      (additionSlope r t u htu).val ^ 2 - 3 * r := by
  simp only [node, toAffine, addX, zero_mul, add_zero, additionSlope]
  field_simp [htu] <;> ring

lemma node_addY (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    (node r).toAffine.addY (t.val ^ 2 - 3 * r) (u.val ^ 2 - 3 * r)
      (t.val * (t.val ^ 2 - 3 * r))
      ((t.val ^ 2 + t.val * u.val + u.val ^ 2 - 3 * r) / (t.val + u.val)) =
      (additionSlope r t u htu).val * ((additionSlope r t u htu).val ^ 2 - 3 * r) := by
  simp only [node, toAffine, addY, negAddY, negY, addX, zero_mul,
    add_zero, sub_zero, additionSlope]
  field_simp [htu] <;> ring

lemma slopePoint_add_of_sum_ne_zero (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    slopePoint r h2 t + slopePoint r h2 u = slopePoint r h2 (additionSlope r t u htu) := by
  have hxy : ¬ (t.val ^ 2 - 3 * r = u.val ^ 2 - 3 * r ∧
      t.val * (t.val ^ 2 - 3 * r) = (node r).toAffine.negY
        (u.val ^ 2 - 3 * r) (u.val * (u.val ^ 2 - 3 * r))) := by
    rintro ⟨hx, hy⟩
    simp only [node, toAffine, negY, zero_mul, sub_zero] at hy
    have hz : (t.val + u.val) * (t.val ^ 2 - 3 * r) = 0 := by
      linear_combination hy + u.val * hx
    exact (mul_ne_zero htu (sub_ne_zero.mpr t.property)) hz
  unfold slopePoint
  rw [Point.add_some hxy]
  have hslope := node_native_slope r h2 t u htu
  have hx := node_addX r t u htu
  have hy := node_addY r t u htu
  simp only [← hslope] at hx hy
  congr 1

lemma slopePoint_add_of_sum_zero (t u : Slope r) (htu : t.val + u.val = 0) :
    slopePoint r h2 t + slopePoint r h2 u = 0 := by
  have hu : u.val = -t.val := eq_neg_of_add_eq_zero_right htu
  unfold slopePoint
  apply Point.add_of_Y_eq
  · rw [hu]
    ring
  · simp only [node, toAffine, negY, zero_mul, sub_zero, hu]
    ring

end VasiuICM.NativeNodeSlopeParameterization
#print axioms VasiuICM.NativeNodeSlopeParameterization.node_native_slope
#print axioms VasiuICM.NativeNodeSlopeParameterization.slopePoint_add_of_sum_ne_zero
#print axioms VasiuICM.NativeNodeSlopeParameterization.slopePoint_add_of_sum_zero
