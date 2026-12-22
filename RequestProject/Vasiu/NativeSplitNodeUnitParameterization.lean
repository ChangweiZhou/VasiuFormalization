import RequestProject.Vasiu.NativeNodeSlopeParameterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Möbius parametrization of the actual split nodal nonsingular locus,
including infinity. The splitting root is explicit; no group homomorphism
or automatic existence of a splitting root is asserted.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeNodeSlopeParameterization
open WeierstrassCurve WeierstrassSingularShortNormalForms
variable {k : Type*} [Field k] (r s : k)
  (h2 : (2 : k) ≠ 0) (hs : s ≠ 0) (hS : s ^ 2 = 3 * r)

include hS in
private lemma slope_sub_ne (t : Slope r) : t.val - s ≠ 0 := by
  intro h
  have ht : t.val = s := sub_eq_zero.mp h
  exact t.property (ht ▸ hS)

include hS in
private lemma slope_add_ne (t : Slope r) : t.val + s ≠ 0 := by
  intro h
  have ht : t.val = -s := eq_neg_of_add_eq_zero_left h
  apply t.property
  rw [ht, neg_sq, hS]

def slopeUnit (t : Slope r) : kˣ :=
  Units.mk0 ((t.val + s) / (t.val - s))
    (div_ne_zero (slope_add_ne r s hS t) (slope_sub_ne r s hS t))

include h2 hs in
lemma slopeUnit_ne_one (t : Slope r) : slopeUnit r s hS t ≠ 1 := by
  intro he
  have hv := congrArg (fun u : kˣ => (u : k)) he
  change (t.val + s) / (t.val - s) = 1 at hv
  have hv' := (div_eq_iff (slope_sub_ne r s hS t)).mp hv
  have hz : 2 * s = 0 := by linear_combination hv'
  exact (mul_ne_zero h2 hs) hz

include h2 hs hS in
private lemma unit_slope_valid (u : kˣ) (hu : u ≠ 1) :
    (s * ((u : k) + 1) / ((u : k) - 1)) ^ 2 ≠ 3 * r := by
  have hu0 : (u : k) ≠ 0 := u.ne_zero
  have hu1 : (u : k) - 1 ≠ 0 := by
    intro h
    apply hu
    apply Units.ext
    exact sub_eq_zero.mp h
  intro he
  rw [← hS] at he
  field_simp [hu1] at he
  have hz : 4 * s ^ 2 * (u : k) = 0 := by linear_combination s ^ 2 * he
  have h4 : (4 : k) ≠ 0 := by convert pow_ne_zero 2 h2 using 1 <;> norm_num
  exact (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hs)) hu0) hz

def unitSlope (u : kˣ) (hu : u ≠ 1) : Slope r :=
  ⟨s * ((u : k) + 1) / ((u : k) - 1), unit_slope_valid r s h2 hs hS u hu⟩

lemma slopeUnit_unitSlope (u : kˣ) (hu : u ≠ 1) :
    slopeUnit r s hS (unitSlope r s h2 hs hS u hu) = u := by
  have hu1 : (u : k) - 1 ≠ 0 := by
    intro h
    exact hu (Units.ext (sub_eq_zero.mp h))
  apply Units.ext
  change ((s * ((u : k) + 1) / ((u : k) - 1) + s) /
    (s * ((u : k) + 1) / ((u : k) - 1) - s)) = (u : k)
  have hn : s * ((u : k) + 1) / ((u : k) - 1) + s =
      2 * s * (u : k) / ((u : k) - 1) := by field_simp [hu1]; ring
  have hd : s * ((u : k) + 1) / ((u : k) - 1) - s =
      2 * s / ((u : k) - 1) := by field_simp [hu1]; ring
  rw [hn, hd]
  field_simp [hu1, h2, hs]

lemma unitSlope_slopeUnit (t : Slope r) :
    unitSlope r s h2 hs hS (slopeUnit r s hS t)
      (slopeUnit_ne_one r s h2 hs hS t) = t := by
  apply Subtype.ext
  change s * ((t.val + s) / (t.val - s) + 1) /
    ((t.val + s) / (t.val - s) - 1) = t.val
  have ht := slope_sub_ne r s hS t
  have hn : (t.val + s) / (t.val - s) + 1 = 2 * t.val / (t.val - s) := by
    field_simp [ht]
    ring
  have hd : (t.val + s) / (t.val - s) - 1 = 2 * s / (t.val - s) := by
    field_simp [ht]
    ring
  rw [hn, hd]
  field_simp [ht, h2, hs] <;> ring

local instance : DecidableEq k := Classical.decEq k

def optionSlopeUnitEquiv : Option (Slope r) ≃ kˣ where
  toFun := fun t => match t with | none => 1 | some t => slopeUnit r s hS t
  invFun := fun u => if hu : u = 1 then none else some (unitSlope r s h2 hs hS u hu)
  left_inv := by
    intro t
    cases t with
    | none => simp
    | some t =>
      simp only [dif_neg (slopeUnit_ne_one r s h2 hs hS t)]
      exact congrArg some (unitSlope_slopeUnit r s h2 hs hS t)
  right_inv := by
    intro u
    by_cases hu : u = 1
    · subst u
      simp
    · simp only [dif_neg hu]
      exact slopeUnit_unitSlope r s h2 hs hS u hu

/-- Native node points, with infinity mapped to 1. This is a set equivalence;
its compatibility with native addition is deliberately not asserted. -/
def nodeUnitEquiv : (node r).toAffine.Point ≃ kˣ :=
  (nodeSlopeEquiv r h2).trans (optionSlopeUnitEquiv r s h2 hs hS)

lemma nodeUnitEquiv_zero : nodeUnitEquiv r s h2 hs hS 0 = 1 := rfl

end VasiuICM.NativeNodeSlopeParameterization
#print axioms VasiuICM.NativeNodeSlopeParameterization.optionSlopeUnitEquiv
#print axioms VasiuICM.NativeNodeSlopeParameterization.nodeUnitEquiv
#print axioms VasiuICM.NativeNodeSlopeParameterization.nodeUnitEquiv_zero
