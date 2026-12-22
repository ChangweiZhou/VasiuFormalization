import RequestProject.Vasiu.WeierstrassSingularShortNormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Native nonsingular points of y²=x²(x+3r), including infinity, parametrized
by slope t=y/x away from the two excluded tangent slopes. No group law claim.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeNodeSlopeParameterization
open WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassSingularShortNormalForms
variable {k : Type*} [Field k] (r : k)

lemma node_nonsingular_iff (h2 : (2 : k) ≠ 0) (x y : k) :
    (node r).toAffine.Nonsingular x y ↔ (node r).toAffine.Equation x y ∧ x ≠ 0 := by
  constructor
  · intro h
    have he := (Affine.nonsingular_iff' x y).mp h
    refine ⟨he.1, ?_⟩
    intro hx
    have hy : y = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      simpa [node_equation, hx] using! he.1
    subst x
    subst y
    simpa [Affine.nonsingular_zero, node] using! h
  · rintro ⟨he, hx⟩
    apply (Affine.nonsingular_iff' x y).mpr
    refine ⟨he, ?_⟩
    simp only [node, toAffine, zero_mul, zero_add, sub_zero, zero_sub, add_zero]
    change -(3 * x ^ 2 + 2 * (3 * r) * x) ≠ 0 ∨ 2 * y ≠ 0
    by_cases hy : y = 0
    · left
      intro hd
      have he' := (node_equation r x y).mp he
      rw [hy] at he'
      have hx3 : x ^ 3 = 0 := by linear_combination -x * hd + 2 * he'
      exact hx (eq_zero_of_pow_eq_zero hx3)
    · exact Or.inr (mul_ne_zero h2 hy)

lemma slope_square (h2 : (2 : k) ≠ 0) {x y : k}
    (h : (node r).toAffine.Nonsingular x y) : (y / x) ^ 2 = x + 3 * r := by
  obtain ⟨he, hx⟩ := (node_nonsingular_iff r h2 x y).mp h
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hx)]
  have he' := (node_equation r x y).mp he
  linear_combination he'

/-- Finite slope parameters; the two possibly nonsplit tangent directions
are removed by the single condition t² != 3r. -/
abbrev Slope := {t : k // t ^ 2 ≠ 3 * r}

def slopePoint (h2 : (2 : k) ≠ 0) (t : Slope r) : (node r).toAffine.Point :=
  Point.some _ _ ((node_nonsingular_iff r h2 (t.val ^ 2 - 3 * r)
    (t.val * (t.val ^ 2 - 3 * r))).mpr ⟨by
    rw [node_equation]
    ring, sub_ne_zero.mpr t.property⟩)

lemma pointSlope_valid (h2 : (2 : k) ≠ 0) {x y : k}
    (h : (node r).toAffine.Nonsingular x y) : (y / x) ^ 2 ≠ 3 * r := by
  intro he
  have hx := ((node_nonsingular_iff r h2 x y).mp h).2
  have hs := slope_square r h2 h
  apply hx
  linear_combination he - hs

def pointSlope (h2 : (2 : k) ≠ 0) : (node r).toAffine.Point → Option (Slope r)
  | .zero => none
  | .some x y h => some ⟨y / x, pointSlope_valid r h2 h⟩

def slopeToPoint (h2 : (2 : k) ≠ 0) : Option (Slope r) → (node r).toAffine.Point
  | none => 0
  | some t => slopePoint r h2 t

lemma pointSlope_slopePoint (h2 : (2 : k) ≠ 0) (t : Slope r) :
    pointSlope r h2 (slopePoint r h2 t) = some t := by
  apply congrArg some
  apply Subtype.ext
  change (t.val * (t.val ^ 2 - 3 * r)) / (t.val ^ 2 - 3 * r) = t.val
  exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr t.property)

lemma slopePoint_pointSlope (h2 : (2 : k) ≠ 0) {x y : k}
    (h : (node r).toAffine.Nonsingular x y) :
    slopePoint r h2 ⟨y / x, pointSlope_valid r h2 h⟩ = Point.some _ _ h := by
  have hx := ((node_nonsingular_iff r h2 x y).mp h).2
  have hx' : (y / x) ^ 2 - 3 * r = x := by
    rw [slope_square r h2 h]
    ring
  have hy' : (y / x) * ((y / x) ^ 2 - 3 * r) = y := by
    rw [hx']
    exact div_mul_cancel₀ _ hx
  unfold slopePoint
  congr 1 <;> assumption

/-- Actual native nonsingular locus including infinity; only an equivalence of
sets is asserted. Compatibility with addition is a separate obligation. -/
def nodeSlopeEquiv (h2 : (2 : k) ≠ 0) : (node r).toAffine.Point ≃ Option (Slope r) where
  toFun := pointSlope r h2
  invFun := slopeToPoint r h2
  left_inv := by
    intro P
    cases P with
    | zero => rfl
    | some _ _ h => exact slopePoint_pointSlope r h2 h
  right_inv := by
    intro t
    cases t with
    | none => rfl
    | some t => exact pointSlope_slopePoint r h2 t

end VasiuICM.NativeNodeSlopeParameterization
#print axioms VasiuICM.NativeNodeSlopeParameterization.node_nonsingular_iff
#print axioms VasiuICM.NativeNodeSlopeParameterization.nodeSlopeEquiv
