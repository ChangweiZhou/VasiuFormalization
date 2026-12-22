import RequestProject.Vasiu.NativeSplitNodeUnitParameterization
import RequestProject.Vasiu.NativeNodeSlopeAddition

/-! Multiplicativity is proved from the native node addition formulas; the
previous set equivalence is not used to define an alternative group law.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeNodeSlopeParameterization
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassSingularShortNormalForms
variable {k : Type*} [Field k] (r s : k)
  (h2 : (2 : k) ≠ 0) (hs : s ≠ 0) (hS : s ^ 2 = 3 * r)
local instance : DecidableEq k := Classical.decEq k

include hS in
private lemma tangent_denominator_ne (t : Slope r) : t.val - s ≠ 0 := by
  intro h
  apply t.property
  rw [sub_eq_zero.mp h, hS]

lemma slopeUnit_additionSlope (t u : Slope r) (htu : t.val + u.val ≠ 0) :
    slopeUnit r s hS (additionSlope r t u htu) =
      slopeUnit r s hS t * slopeUnit r s hS u := by
  apply Units.ext
  change (((t.val * u.val + 3 * r) / (t.val + u.val) + s) /
    ((t.val * u.val + 3 * r) / (t.val + u.val) - s)) =
      ((t.val + s) / (t.val - s)) * ((u.val + s) / (u.val - s))
  have hn : (t.val * u.val + 3 * r) / (t.val + u.val) + s =
      (t.val + s) * (u.val + s) / (t.val + u.val) := by
    field_simp [htu]
    linear_combination -hS
  have hd : (t.val * u.val + 3 * r) / (t.val + u.val) - s =
      (t.val - s) * (u.val - s) / (t.val + u.val) := by
    field_simp [htu]
    linear_combination -hS
  rw [hn, hd]
  field_simp [htu, tangent_denominator_ne r s hS t, tangent_denominator_ne r s hS u] <;> ring

lemma slopeUnit_mul_of_sum_zero (t u : Slope r) (htu : t.val + u.val = 0) :
    slopeUnit r s hS t * slopeUnit r s hS u = 1 := by
  have hu : u.val = -t.val := eq_neg_of_add_eq_zero_right htu
  have htne := tangent_denominator_ne r s hS t
  have hune := tangent_denominator_ne r s hS u
  rw [hu] at hune
  apply Units.ext
  change ((t.val + s) / (t.val - s)) * ((u.val + s) / (u.val - s)) = 1
  rw [hu]
  field_simp [htne, hune] <;> ring

lemma nodeUnitEquiv_slopePoint (t : Slope r) :
    nodeUnitEquiv r s h2 hs hS (slopePoint r h2 t) = slopeUnit r s hS t := by
  change optionSlopeUnitEquiv r s h2 hs hS (pointSlope r h2 (slopePoint r h2 t)) = _
  rw [pointSlope_slopePoint]
  rfl

lemma nodeUnitEquiv_add_slopes (t u : Slope r) :
    nodeUnitEquiv r s h2 hs hS (slopePoint r h2 t + slopePoint r h2 u) =
      nodeUnitEquiv r s h2 hs hS (slopePoint r h2 t) *
        nodeUnitEquiv r s h2 hs hS (slopePoint r h2 u) := by
  by_cases htu : t.val + u.val = 0
  · rw [slopePoint_add_of_sum_zero r h2 t u htu, nodeUnitEquiv_zero,
      nodeUnitEquiv_slopePoint, nodeUnitEquiv_slopePoint]
    exact (slopeUnit_mul_of_sum_zero r s hS t u htu).symm
  · rw [slopePoint_add_of_sum_ne_zero r h2 t u htu,
      nodeUnitEquiv_slopePoint, nodeUnitEquiv_slopePoint, nodeUnitEquiv_slopePoint]
    exact slopeUnit_additionSlope r s hS t u htu

/-- Compatibility with the independently defined native group operation. -/
theorem nodeUnitEquiv_add (P Q : (node r).toAffine.Point) :
    nodeUnitEquiv r s h2 hs hS (P + Q) =
      nodeUnitEquiv r s h2 hs hS P * nodeUnitEquiv r s h2 hs hS Q := by
  cases P with
  | zero =>
    change nodeUnitEquiv r s h2 hs hS Q = 1 * nodeUnitEquiv r s h2 hs hS Q
    exact (one_mul _).symm
  | @some x y hP =>
    cases Q with
    | zero =>
      change nodeUnitEquiv r s h2 hs hS (Point.some _ _ hP) =
        nodeUnitEquiv r s h2 hs hS (Point.some _ _ hP) * 1
      exact (mul_one _).symm
    | @some x' y' hQ =>
      rw [← slopePoint_pointSlope r h2 hP, ← slopePoint_pointSlope r h2 hQ]
      exact nodeUnitEquiv_add_slopes r s h2 hs hS _ _

/-- The native smooth-point group of the split node is multiplicative kˣ.
The additive native group is only re-tagged by Multiplicative. -/
def nodeUnitMulEquiv : Multiplicative (node r).toAffine.Point ≃* kˣ where
  toFun := fun P => nodeUnitEquiv r s h2 hs hS P.toAdd
  invFun := fun u => Multiplicative.ofAdd ((nodeUnitEquiv r s h2 hs hS).symm u)
  left_inv := fun P => congrArg Multiplicative.ofAdd
    ((nodeUnitEquiv r s h2 hs hS).symm_apply_apply P.toAdd)
  right_inv := fun u => (nodeUnitEquiv r s h2 hs hS).apply_symm_apply u
  map_mul' := fun P Q => nodeUnitEquiv_add r s h2 hs hS P.toAdd Q.toAdd

end VasiuICM.NativeNodeSlopeParameterization
#print axioms VasiuICM.NativeNodeSlopeParameterization.nodeUnitEquiv_add
#print axioms VasiuICM.NativeNodeSlopeParameterization.nodeUnitMulEquiv
