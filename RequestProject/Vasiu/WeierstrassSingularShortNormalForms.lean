import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Explicit singular normal forms in residue characteristic different from 2 and 3.
This is only polynomial classification. No torsion-specialization, semistable
reduction, split-node, or good-reduction theorem is asserted here. The native
`toShortNF` already supplies the preceding coordinate change for arbitrary curves.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassSingularShortNormalForms
open WeierstrassCurve
variable {F : Type*} [Field F]

private lemma constants_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (16 : F) ≠ 0 ∧ (27 : F) ≠ 0 ∧ (48 : F) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · convert pow_ne_zero 4 h2 using 1 <;> norm_num
  · convert pow_ne_zero 3 h3 using 1 <;> norm_num
  · convert mul_ne_zero (pow_ne_zero 4 h2) h3 using 1 <;> norm_num

/-- The explicit cusp equation, with no chosen square root or field extension. -/
def cusp : WeierstrassCurve F := ⟨0, 0, 0, 0, 0⟩

/-- The translated node equation `y² = x²(x+3r)`.
For `r ≠ 0`, its tangent quadratic is nondegenerate; it need not split over F. -/
def node (r : F) : WeierstrassCurve F := ⟨0, 3 * r, 0, 0, 0⟩

variable (W : WeierstrassCurve F) [W.IsShortNF]

lemma short_discriminant_relation (h2 : (2 : F) ≠ 0) (hΔ : W.Δ = 0) :
    4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 = 0 := by
  rw [W.Δ_of_isShortNF] at hΔ
  have h16 : (16 : F) ≠ 0 := by
    convert pow_ne_zero 4 h2 using 1 <;> norm_num
  exact (mul_eq_zero.mp hΔ).resolve_left (neg_ne_zero.mpr h16)

theorem short_eq_cusp (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : W.Δ = 0) (hc : W.c₄ = 0) : W = cusp := by
  obtain ⟨h16, h27, h48⟩ := constants_ne_zero h2 h3
  rw [W.c₄_of_isShortNF] at hc
  have ha : W.a₄ = 0 := (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr h48)
  have hd := short_discriminant_relation W h2 hΔ
  rw [ha] at hd
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, zero_add] at hd
  have hb : W.a₆ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hd).resolve_left h27)
  ext <;> simp [cusp, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
    W.a₃_of_isShortNF, ha, hb]

/-- A singular short equation with nonzero c4 admits the native translation
`x ↦ x+r` to `y²=x²(x+3r)`, with r nonzero. -/
theorem short_exists_node (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0) :
    ∃ r : F, r ≠ 0 ∧ (VariableChange.mk 1 r 0 0 • W) = node r := by
  have ha : W.a₄ ≠ 0 := by
    intro h
    apply hc
    rw [W.c₄_of_isShortNF, h, mul_zero]
  have hd := short_discriminant_relation W h2 hΔ
  let r : F := -(3 * W.a₆) / (2 * W.a₄)
  have hA : W.a₄ = -3 * r ^ 2 := by
    dsimp [r]
    field_simp [h2, ha]
    linear_combination hd
  have hB : W.a₆ = 2 * r ^ 3 := by
    dsimp [r]
    field_simp [h2, ha]
    linear_combination W.a₆ * hd
  have hr : r ≠ 0 := by
    intro h
    apply ha
    simpa [h] using! hA
  refine ⟨r, hr, ?_⟩
  ext <;> simp [node, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF, hA, hB] <;> ring

lemma cusp_equation (x y : F) : (cusp (F := F)).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 := by
  simp [Affine.equation_iff, cusp]

lemma node_equation (r x y : F) :
    (node r).toAffine.Equation x y ↔ y ^ 2 = x ^ 2 * (x + 3 * r) := by
  rw [Affine.equation_iff]
  simp only [node, zero_mul, add_zero]
  congr 1 <;> ring

end VasiuICM.WeierstrassSingularShortNormalForms

#print axioms VasiuICM.WeierstrassSingularShortNormalForms.short_eq_cusp
#print axioms VasiuICM.WeierstrassSingularShortNormalForms.short_exists_node
#print axioms VasiuICM.WeierstrassSingularShortNormalForms.node_equation
