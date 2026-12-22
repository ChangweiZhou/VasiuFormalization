import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import RequestProject.Vasiu.StandardModularLevelNineChecksP
import RequestProject.Vasiu.StandardModularLevelNineChecksQ

/-!
# Level nine over level three: the group law in the fibres

Iteration 2, track B (`docs/ITERATION_02_LOG.md`).  This module turns the kernel-checked
identities of `StandardModularLevelNineChecksP` / `…ChecksQ` into statements about the group
of points of the level-three curve over an arbitrary field `F`.

Setting (`FieldParams`): `ω, c ∈ F` with `ω² + ω + 1 = 0` and `3, c, e = 3c + ω², f = 3c - ω`
nonzero.  The curve is `E : y² + a₁xy + a₃y = x³`, `a₁ = 3c - 1`, `a₃ = (ω - 1)c² + (ω + 2)c/3`,
with the level-three basis `T = (0, 0)`, `Q₀ = (c, (1 - ω)c/3)`.

* `curve_isElliptic`, `T_three`, `Q0_three`, `Q0_not_mem_zmultiples_T`: the level-three
  structure in the fibre (points of order three, independent);
* for cube roots `(u, v)` of `κ_u, κ_v`: the explicit points `P(u, v)`, `Q(u, v)`;
  `PRoots.three_nsmul`: `3 • P = T`; `QRoots.three_nsmul`: `3 • Q = Q₀`;
* `PRoots.point_mulU` / `point_mulV` (and the same for `Q`): replacing `u` by `ωu` adds `T`,
  replacing `v` by `ωv` adds `Q₀` — the Galois (Kummer) equivariance.
-/

set_option linter.unusedSectionVars false

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm WeierstrassCurve WeierstrassCurve.Affine

/-- Level-three parameters with values in a field. -/
structure FieldParams (F : Type*) [Field F] where
  /-- A primitive cube root of unity. -/
  w : F
  /-- The coordinate of the level-three curve. -/
  c : F
  hw : w ^ 2 + w + 1 = 0
  h3 : (3 : F) ≠ 0
  hc : c ≠ 0
  he : 3 * c + w ^ 2 ≠ 0
  hf : 3 * c - w ≠ 0

namespace FieldParams

variable {F : Type*} [Field F] (p : FieldParams F)

/-- `a₁ = 3c - 1`. -/
def a1 : F := 3 * p.c - 1
/-- `a₃ = (ω - 1)c² + (ω + 2)c/3`. -/
def a3 : F := (p.w - 1) * p.c ^ 2 + (p.w + 2) * p.c * (3 : F)⁻¹
/-- The level-three curve `y² + a₁xy + a₃y = x³`. -/
def curve : WeierstrassCurve F := ⟨p.a1, 0, p.a3, 0, 0⟩
/-- The scaling factor `λ = 27 c e`. -/
def lam : F := 27 * p.c * (3 * p.c + p.w ^ 2)

theorem w_ne_zero : p.w ≠ 0 := by
  intro h
  have := p.hw
  rw [h] at this
  norm_num at this

theorem w_sub_one_ne_zero : p.w - 1 ≠ 0 := by
  intro h
  apply p.h3
  linear_combination p.hw - (p.w + 2) * h

theorem w_add_two_ne_zero : p.w + 2 ≠ 0 := by
  intro h
  apply p.h3
  linear_combination p.hw - (p.w - 1) * h

theorem lam_ne_zero : p.lam ≠ 0 := by
  unfold lam
  exact mul_ne_zero (mul_ne_zero (by rw [show (27:F) = 3^3 by norm_num]; exact pow_ne_zero 3 p.h3) p.hc) p.he

theorem w_sub_one_mul_a3 : (p.w - 1) * p.a3 = -(p.c * p.w * (3 * p.c + p.w ^ 2)) := by
  unfold a3
  linear_combination (p.c * (p.c + (3 : F)⁻¹ + p.w - 1)) * p.hw + (-p.c) * (mul_inv_cancel₀ p.h3)

theorem a3_ne_zero : p.a3 ≠ 0 := by
  intro h
  have h' := p.w_sub_one_mul_a3
  rw [h, mul_zero, zero_eq_neg] at h'
  exact mul_ne_zero (mul_ne_zero p.hc p.w_ne_zero) p.he h' 

theorem smooth_eq : p.a1 ^ 3 - 27 * p.a3 = (3 * p.c - p.w) ^ 3 := by
  unfold a1 a3
  linear_combination (-9 * p.c + p.w - 1) * p.hw + (-9 * p.c * (p.w + 2)) * (mul_inv_cancel₀ p.h3)

theorem curve_Δ : p.curve.Δ = p.a3 ^ 3 * (p.a1 ^ 3 - 27 * p.a3) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

instance curve_isElliptic : p.curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve_Δ, smooth_eq, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ p.a3_ne_zero) (pow_ne_zero _ p.hf)

@[simp] theorem curve_a₁ : p.curve.a₁ = p.a1 := rfl
@[simp] theorem curve_a₂ : p.curve.a₂ = 0 := rfl
@[simp] theorem curve_a₃ : p.curve.a₃ = p.a3 := rfl
@[simp] theorem curve_a₄ : p.curve.a₄ = 0 := rfl
@[simp] theorem curve_a₆ : p.curve.a₆ = 0 := rfl

/-! ### The level-three basis in the fibre -/

/-- The `y`-coordinate of `Q₀`. -/
def yQ0 : F := (1 - p.w) * p.c * (3 : F)⁻¹

theorem T_nonsingular : p.curve.toAffine.Nonsingular 0 0 := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp

theorem Q0_nonsingular : p.curve.toAffine.Nonsingular p.c p.yQ0 := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆, a1, a3, yQ0]
  linear_combination (-p.c ^ 3 * (3 : F)⁻¹) * p.hw + (-p.c ^ 2 * (-p.c + (3 : F)⁻¹ * p.w - (3 : F)⁻¹)) * (mul_inv_cancel₀ p.h3)

/-- The first level-three point `T = (0, 0)`. -/
def T : p.curve.toAffine.Point := .some _ _ p.T_nonsingular
/-- The second level-three point `Q₀ = (c, (1 - ω)c/3)`. -/
def Q0 : p.curve.toAffine.Point := .some _ _ p.Q0_nonsingular

theorem some_eq_some {x₁ y₁ x₂ y₂ : F} (h₁ : p.curve.toAffine.Nonsingular x₁ y₁)
    (h₂ : p.curve.toAffine.Nonsingular x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.some _ _ h₁ = Point.some _ _ h₂ := by
  subst hx; subst hy; rfl

variable [DecidableEq F]

theorem three_nsmul_of_double {x y : F} (h : p.curve.toAffine.Nonsingular x y)
    (hy : y ≠ p.curve.toAffine.negY x y)
    (hX : p.curve.toAffine.addX x x (p.curve.toAffine.slope x x y y) = x)
    (hY : p.curve.toAffine.negAddY x x y (p.curve.toAffine.slope x x y y) = y) :
    (3 : ℕ) • Point.some _ _ h = 0 := by
  have h2 : Point.some _ _ h + Point.some _ _ h = -Point.some _ _ h := by
    rw [Point.add_self_of_Y_ne' hy]
    exact congrArg Neg.neg (p.some_eq_some _ _ hX hY)
  rw [three_nsmul, ← add_assoc, h2, neg_add_cancel]

theorem T_three : (3 : ℕ) • p.T = 0 := by
  have hy : (0 : F) ≠ p.curve.toAffine.negY 0 0 := by
    simp only [negY, curve_a₁, curve_a₃]
    intro h
    exact p.a3_ne_zero (by linear_combination h)
  have hslope : p.curve.toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]
    simp
  refine p.three_nsmul_of_double _ hy ?_ ?_ <;> simp [hslope]

/-- The tangent denominator at `Q₀`. -/
theorem Q0_tangentDen : p.yQ0 - p.curve.toAffine.negY p.c p.yQ0 =
    (p.w + 2) * p.c * (3 * p.c - p.w) * (3 : F)⁻¹ := by
  simp only [negY, curve_a₁, curve_a₃, a1, a3, yQ0]
  linear_combination (p.c * (3 : F)⁻¹) * p.hw + (-p.c * (p.c * p.w + 2 * p.c - 1)) * (mul_inv_cancel₀ p.h3)

theorem Q0_three : (3 : ℕ) • p.Q0 = 0 := by
  have hden : p.yQ0 - p.curve.toAffine.negY p.c p.yQ0 ≠ 0 := by
    rw [Q0_tangentDen]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.w_add_two_ne_zero p.hc) p.hf)
      (inv_ne_zero p.h3)
  have hy : p.yQ0 ≠ p.curve.toAffine.negY p.c p.yQ0 := sub_ne_zero.mp hden
  have hslope : p.curve.toAffine.slope p.c p.c p.yQ0 p.yQ0 = 1 := by
    rw [slope_of_Y_ne rfl hy, div_eq_one_iff_eq hden]
    simp only [negY, curve_a₁, curve_a₂, curve_a₃, curve_a₄, a1, a3, yQ0]
    linear_combination (p.c * (p.c * p.w - p.c - 1)) * (mul_inv_cancel₀ p.h3)
  refine p.three_nsmul_of_double _ hy ?_ ?_
  · rw [hslope]; simp [a1]; ring
  · rw [hslope]; simp [a1]; ring

theorem Q0_ne_T : p.Q0 ≠ p.T := by
  intro h
  simp only [Q0, T, Point.some.injEq] at h
  exact p.hc h.1

theorem Q0_ne_neg_T : p.Q0 ≠ -p.T := by
  intro h
  simp only [Q0, T, Point.neg_some, Point.some.injEq] at h
  exact p.hc h.1


/-! ### Scaled coordinates: generic chord–tangent glue -/

omit [DecidableEq F] in
theorem equation_scaled {X Y : F}
    (h : Y * Y + p.lam * p.a1 * X * Y + p.lam ^ 3 * p.a3 * Y = X * X * X) :
    p.curve.toAffine.Equation (X / p.lam ^ 2) (Y / p.lam ^ 3) := by
  have hl := p.lam_ne_zero
  rw [equation_iff]
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  field_simp
  linear_combination h

omit [DecidableEq F] in
theorem negY_scaled (X Y : F) : p.curve.toAffine.negY (X / p.lam ^ 2) (Y / p.lam ^ 3) =
    (-Y - p.lam * p.a1 * X - p.lam ^ 3 * p.a3) / p.lam ^ 3 := by
  have hl := p.lam_ne_zero
  simp only [negY, curve_a₁, curve_a₃]
  field_simp
  try ring

omit [DecidableEq F] in
theorem addX_scaled (X₁ X₂ M K : F) (hK : K ≠ 0) :
    p.curve.toAffine.addX (X₁ / p.lam ^ 2) (X₂ / p.lam ^ 2) (M / (p.lam * K)) =
      (M ^ 2 + p.lam * p.a1 * M * K - (X₁ + X₂) * K ^ 2) / (p.lam ^ 2 * K ^ 2) := by
  have hl := p.lam_ne_zero
  simp only [addX, curve_a₁, curve_a₂]
  field_simp
  try ring

omit [DecidableEq F] in
theorem negAddY_scaled (X₁ X₂ Y₁ M K X₃ : F) (hK : K ≠ 0)
    (hX : p.curve.toAffine.addX (X₁ / p.lam ^ 2) (X₂ / p.lam ^ 2) (M / (p.lam * K)) =
      X₃ / p.lam ^ 2) :
    p.curve.toAffine.negAddY (X₁ / p.lam ^ 2) (X₂ / p.lam ^ 2) (Y₁ / p.lam ^ 3)
        (M / (p.lam * K)) = (M * (X₃ - X₁) + Y₁ * K) / (p.lam ^ 3 * K) := by
  have hl := p.lam_ne_zero
  rw [negAddY, hX]
  field_simp
  try ring

/-- **Chord glue.**  Two points with scaled coordinates `(Xᵢ/λ², Yᵢ/λ³)`, distinct `x`
(certified by `(X₁ - X₂) Zn = Kz ≠ 0`), slope `M/(λK)`, and the third point
`(X₃/λ², negY(X₃/λ², Y₃/λ³))` given by the cleared identities `hX`, `hY`. -/
theorem add_chord {X₁ Y₁ X₂ Y₂ Zn Kz M K X₃ Y₃ : F}
    (h₁ : p.curve.toAffine.Nonsingular (X₁ / p.lam ^ 2) (Y₁ / p.lam ^ 3))
    (h₂ : p.curve.toAffine.Nonsingular (X₂ / p.lam ^ 2) (Y₂ / p.lam ^ 3))
    (hZ : (X₁ - X₂) * Zn = Kz) (hKz : Kz ≠ 0) (hK : K ≠ 0)
    (hM : M * (X₁ - X₂) = (Y₁ - Y₂) * K)
    (hX : M ^ 2 + p.lam * p.a1 * M * K - (X₁ + X₂) * K ^ 2 = X₃ * K ^ 2)
    (hY : M * (X₃ - X₁) + Y₁ * K = Y₃ * K) :
    ∃ h₃ : p.curve.toAffine.Nonsingular (X₃ / p.lam ^ 2)
        (p.curve.toAffine.negY (X₃ / p.lam ^ 2) (Y₃ / p.lam ^ 3)),
      Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  have hl := p.lam_ne_zero
  have hX12 : X₁ - X₂ ≠ 0 := fun h => hKz (by rw [← hZ, h, zero_mul])
  have hx : X₁ / p.lam ^ 2 ≠ X₂ / p.lam ^ 2 := by
    intro h; apply hX12; field_simp at h; linear_combination h
  have hslope : p.curve.toAffine.slope (X₁ / p.lam ^ 2) (X₂ / p.lam ^ 2) (Y₁ / p.lam ^ 3)
      (Y₂ / p.lam ^ 3) = M / (p.lam * K) := by
    rw [slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx) (mul_ne_zero hl hK)]
    field_simp
    linear_combination (-1 : F) * hM
  have hAX : p.curve.toAffine.addX (X₁ / p.lam ^ 2) (X₂ / p.lam ^ 2) (M / (p.lam * K)) =
      X₃ / p.lam ^ 2 := by
    rw [addX_scaled _ _ _ _ _ hK, hX]
    field_simp
  have hYY : (M * (X₃ - X₁) + Y₁ * K) / (p.lam ^ 3 * K) = Y₃ / p.lam ^ 3 := by
    rw [hY]; field_simp
  rw [Point.add_of_X_ne hx]
  refine ⟨?_, p.some_eq_some _ _ ?_ ?_⟩
  · have := nonsingular_add h₁ h₂ (fun hxy => hx hxy.left)
    rw [addY, hslope, hAX, negAddY_scaled _ _ _ _ _ _ _ hK hAX] at this
    convert this using 2
    exact hYY.symm
  · rw [hslope, hAX]
  · rw [addY, hslope, hAX, negAddY_scaled _ _ _ _ _ _ _ hK hAX, hYY]

/-- **Tangent glue.**  Doubling a point with scaled coordinates; `D = 2Y + λa₁X + λ³a₃`
is certified nonzero by `D Dn = Kd ≠ 0`, the slope is `M/(λK)`. -/
theorem add_tangent {X Y Dn Kd M K X₃ Y₃ : F}
    (h₁ : p.curve.toAffine.Nonsingular (X / p.lam ^ 2) (Y / p.lam ^ 3))
    (hD : (2 * Y + p.lam * p.a1 * X + p.lam ^ 3 * p.a3) * Dn = Kd) (hKd : Kd ≠ 0) (hK : K ≠ 0)
    (hM : M * (2 * Y + p.lam * p.a1 * X + p.lam ^ 3 * p.a3) = (3 * (X * X) - p.lam * p.a1 * Y) * K)
    (hX : M ^ 2 + p.lam * p.a1 * M * K - 2 * X * K ^ 2 = X₃ * K ^ 2)
    (hY : M * (X₃ - X) + Y * K = Y₃ * K) :
    ∃ h₃ : p.curve.toAffine.Nonsingular (X₃ / p.lam ^ 2)
        (p.curve.toAffine.negY (X₃ / p.lam ^ 2) (Y₃ / p.lam ^ 3)),
      Point.some _ _ h₁ + Point.some _ _ h₁ = Point.some _ _ h₃ := by
  have hl := p.lam_ne_zero
  have hDne : 2 * Y + p.lam * p.a1 * X + p.lam ^ 3 * p.a3 ≠ 0 :=
    fun h => hKd (by rw [← hD, h, zero_mul])
  have hden : Y / p.lam ^ 3 - p.curve.toAffine.negY (X / p.lam ^ 2) (Y / p.lam ^ 3) =
      (2 * Y + p.lam * p.a1 * X + p.lam ^ 3 * p.a3) / p.lam ^ 3 := by
    rw [negY_scaled]; field_simp; ring
  have hy : Y / p.lam ^ 3 ≠ p.curve.toAffine.negY (X / p.lam ^ 2) (Y / p.lam ^ 3) := by
    intro h; apply hDne
    have h0 := hden; rw [← h, sub_self] at h0
    field_simp at h0; linear_combination -h0
  have hslope : p.curve.toAffine.slope (X / p.lam ^ 2) (X / p.lam ^ 2) (Y / p.lam ^ 3)
      (Y / p.lam ^ 3) = M / (p.lam * K) := by
    rw [slope_of_Y_ne rfl hy, hden]
    simp only [curve_a₁, curve_a₂, curve_a₄]
    rw [div_eq_div_iff (div_ne_zero hDne (pow_ne_zero 3 hl)) (mul_ne_zero hl hK)]
    field_simp
    linear_combination (-1 : F) * hM
  have hAX : p.curve.toAffine.addX (X / p.lam ^ 2) (X / p.lam ^ 2) (M / (p.lam * K)) =
      X₃ / p.lam ^ 2 := by
    rw [addX_scaled _ _ _ _ _ hK, show (X + X) = 2 * X by ring, hX]
    field_simp
  have hYY : (M * (X₃ - X) + Y * K) / (p.lam ^ 3 * K) = Y₃ / p.lam ^ 3 := by
    rw [hY]; field_simp
  rw [Point.add_self_of_Y_ne hy]
  refine ⟨?_, p.some_eq_some _ _ ?_ ?_⟩
  · have := nonsingular_add h₁ h₁ (fun hxy => hy hxy.right)
    rw [addY, hslope, hAX, negAddY_scaled _ _ _ _ _ _ _ hK hAX] at this
    convert this using 2
    exact hYY.symm
  · rw [hslope, hAX]
  · rw [addY, hslope, hAX, negAddY_scaled _ _ _ _ _ _ _ hK hAX, hYY]


/-! ### Evaluation of the constants -/

omit [DecidableEq F] in
theorem zpow_eval (a : ZW) : ∀ n, (zpow a n).eval p.w p.c = (a.eval p.w p.c) ^ n
  | 0 => by simp [zpow, zc_eval]
  | n + 1 => by rw [zpow, ZW.eval_mul _ p.hw, zpow_eval a n, pow_succ]

omit [DecidableEq F] in
theorem zW_eval : zW.eval p.w p.c = p.w := by simp [zW, ZW.eval]
omit [DecidableEq F] in
theorem zC_eval : zC.eval p.w p.c = p.c := by simp [zC, ZW.eval]

omit [DecidableEq F] in
theorem zE_eval : zE.eval p.w p.c = 3 * p.c + p.w ^ 2 := by
  simp only [zE, ZW.eval_add, ZW.eval_mul _ p.hw, zc_eval, zW_eval, zC_eval]; push_cast; ring
omit [DecidableEq F] in
theorem zF_eval : zF.eval p.w p.c = 3 * p.c - p.w := by
  simp only [zF, ZW.eval_add, ZW.eval_mul _ p.hw, ZW.eval_neg, zc_eval, zW_eval, zC_eval]
  push_cast; ring

omit [DecidableEq F] in
theorem zLam_eval : zLam.eval p.w p.c = p.lam := by
  simp only [zLam, lam, ZW.eval_mul _ p.hw, zc_eval, zC_eval, zE_eval]; push_cast; ring

omit [DecidableEq F] in
theorem zA1_eval : zA1.eval p.w p.c = p.lam * p.a1 := by
  simp only [zA1, a1, ZW.eval_mul _ p.hw, ZW.eval_add, zc_eval, zC_eval, zLam_eval]
  push_cast; ring

omit [DecidableEq F] in
theorem zA3_eval : zA3.eval p.w p.c = p.lam ^ 3 * p.a3 := by
  simp only [zA3, zLam3d3, a3, lam, ZW.eval_mul _ p.hw, ZW.eval_add, zc_eval, zC_eval,
    zW_eval, zE_eval, zpow_eval, zLam_eval]
  push_cast
  linear_combination (-6561 * (p.w + 2) * p.c ^ 4 * (3 * p.c + p.w ^ 2) ^ 3) *
    (mul_inv_cancel₀ p.h3)

omit [DecidableEq F] in
theorem zXq0_eval : zXq0.eval p.w p.c = p.lam ^ 2 * p.c := by
  simp only [zXq0, ZW.eval_mul _ p.hw, zpow_eval, zLam_eval, zC_eval]

omit [DecidableEq F] in
theorem zYq0_eval : zYq0.eval p.w p.c = p.lam ^ 3 * p.yQ0 := by
  simp only [zYq0, zLam3d3, yQ0, lam, ZW.eval_mul _ p.hw, ZW.eval_add, ZW.eval_neg, zc_eval,
    zC_eval, zW_eval, zE_eval, zpow_eval]
  push_cast
  linear_combination (-6561 * (1 - p.w) * p.c ^ 4 * (3 * p.c + p.w ^ 2) ^ 3) *
    (mul_inv_cancel₀ p.h3)

omit [DecidableEq F] in
theorem unitMonomial_ne_zero (k a b g : ℕ) : (unitMonomial k a b g).eval p.w p.c ≠ 0 := by
  simp only [unitMonomial, ZW.eval_mul _ p.hw, zpow_eval, zc_eval, zC_eval, zE_eval, zF_eval]
  push_cast
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ p.h3) (pow_ne_zero _ p.hc))
    (pow_ne_zero _ p.he)) (pow_ne_zero _ p.hf)

omit [DecidableEq F] in
theorem w_cube : p.w ^ 3 = 1 := by linear_combination (p.w - 1) * p.hw

omit [DecidableEq F] in
theorem T_scaled : p.curve.toAffine.Nonsingular (0 / p.lam ^ 2) (0 / p.lam ^ 3) := by
  simpa using! p.T_nonsingular

omit [DecidableEq F] in
theorem Q0_scaled : p.curve.toAffine.Nonsingular (zXq0.eval p.w p.c / p.lam ^ 2)
    (zYq0.eval p.w p.c / p.lam ^ 3) := by
  have hl := p.lam_ne_zero
  rw [zXq0_eval, zYq0_eval, mul_div_cancel_left₀ _ (pow_ne_zero _ hl),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]
  exact p.Q0_nonsingular

theorem T_eq_scaled : p.T = Point.some _ _ p.T_scaled := p.some_eq_some _ _ (by try simp) (by try simp)

theorem Q0_eq_scaled : p.Q0 = Point.some _ _ p.Q0_scaled := by
  have hl := p.lam_ne_zero
  refine p.some_eq_some _ _ ?_ ?_
  · rw [zXq0_eval, mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]
  · rw [zYq0_eval, mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]


/-! ### The point `P`: `3 • P = T` -/

/-- Cube roots `u³ = κ_u`, `v³ = κ_v` for the point `P`. -/
structure PRoots where
  /-- The first cube root. -/
  u : F
  /-- The second cube root. -/
  v : F
  hu : u ^ 3 = kuP.eval p.w p.c
  hv : v ^ 3 = kvP.eval p.w p.c

namespace PRoots

variable {p} (r : p.PRoots)

/-- Scaled coordinate `X = λ² x`. -/
def X : F := XP.eval p.w p.c r.u r.v
/-- Scaled coordinate `Y = λ³ y`. -/
def Y : F := YP.eval p.w p.c r.u r.v

omit [DecidableEq F] in
theorem nonsingular : p.curve.toAffine.Nonsingular (r.X / p.lam ^ 2) (r.Y / p.lam ^ 3) := by
  rw [← equation_iff_nonsingular]
  refine p.equation_scaled ?_
  have h := P_onCurve p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  simp only [X, Y]
  linear_combination h

/-- **The level-nine point** with coordinates `(X/λ², Y/λ³)`. -/
def point : p.curve.toAffine.Point := .some _ _ r.nonsingular

/-- Replacing `u` by `ωu`. -/
def mulU : p.PRoots :=
  ⟨p.w * r.u, r.v, by rw [mul_pow, p.w_cube, one_mul, r.hu], r.hv⟩
/-- Replacing `v` by `ωv`. -/
def mulV : p.PRoots :=
  ⟨r.u, p.w * r.v, r.hu, by rw [mul_pow, p.w_cube, one_mul, r.hv]⟩

theorem double_eq : ∃ h₃ : p.curve.toAffine.Nonsingular (XdblP.eval p.w p.c r.u r.v / p.lam ^ 2)
      (p.curve.toAffine.negY (XdblP.eval p.w p.c r.u r.v / p.lam ^ 2)
        (YdblP.eval p.w p.c r.u r.v / p.lam ^ 3)),
    r.point + r.point = Point.some _ _ h₃ := by
  have ht := P_tinv p.hw r.hu r.hv
  have hs := P_slopeT p.hw r.hu r.hv
  have hx := P_dblX p.hw r.hu r.hv
  have hy := P_dblY p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  exact p.add_tangent r.nonsingular (Dn := DnP.eval p.w p.c r.u r.v)
    (Kd := KdP.eval p.w p.c) (M := MmuP.eval p.w p.c r.u r.v) (K := KmuP.eval p.w p.c)
    (X₃ := XdblP.eval p.w p.c r.u r.v) (Y₃ := YdblP.eval p.w p.c r.u r.v) (by (try simp only [X, Y]); linear_combination ht)
    (p.unitMonomial_ne_zero _ _ _ _) (p.unitMonomial_ne_zero _ _ _ _)
    (by (try simp only [X, Y]); linear_combination hs) (by (try simp only [X, Y]); linear_combination hx)
    (by (try simp only [X, Y]); linear_combination hy)

theorem chord_eq : ∃ h₃ : p.curve.toAffine.Nonsingular (XdblP.eval p.w p.c r.u r.v / p.lam ^ 2)
      (p.curve.toAffine.negY (XdblP.eval p.w p.c r.u r.v / p.lam ^ 2)
        (YdblP.eval p.w p.c r.u r.v / p.lam ^ 3)),
    p.T + -r.point = Point.some _ _ h₃ := by
  have hxi := P_xinv p.hw r.hu r.hv
  have hs := P_slopeC p.hw r.hu r.hv
  have hx := P_chdX p.hw r.hu r.hv
  have hy := P_chdY p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  have hneg : p.curve.toAffine.Nonsingular (r.X / p.lam ^ 2)
      ((-r.Y - p.lam * p.a1 * r.X - p.lam ^ 3 * p.a3) / p.lam ^ 3) := by
    rw [← negY_scaled]; exact (nonsingular_neg _ _).mpr r.nonsingular
  have hnegpt : -r.point = Point.some _ _ hneg := by
    rw [point, Point.neg_some]; exact p.some_eq_some _ _ rfl (negY_scaled _ _ _)
  rw [T_eq_scaled, hnegpt]
  exact p.add_chord p.T_scaled hneg (Zn := -XnP.eval p.w p.c r.u r.v)
    (Kz := KxP.eval p.w p.c) (M := MellP.eval p.w p.c r.u r.v) (K := KellP.eval p.w p.c)
    (by (try simp only [X, Y]); linear_combination hxi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _) (by (try simp only [X, Y]); linear_combination -hs)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination hy)

/-- **`3 • P = T`** in every fibre. -/
theorem three_nsmul : (3 : ℕ) • r.point = p.T := by
  obtain ⟨h₃, hd⟩ := r.double_eq
  obtain ⟨h₃', hc⟩ := r.chord_eq
  have : r.point + r.point = p.T - r.point := by
    rw [hd, sub_eq_add_neg, hc]
  rw [_root_.three_nsmul, ← add_assoc, this, sub_add_cancel]

/-- **Kummer equivariance**: `u ↦ ωu` adds `T`. -/
theorem point_mulU : r.mulU.point = r.point + p.T := by
  have hxi := P_xinv p.hw r.hu r.hv
  have hx := P_eqTx p.hw r.hu r.hv
  have hy := P_eqTy p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  obtain ⟨h₃, hsum⟩ := p.add_chord r.nonsingular p.T_scaled (Zn := XnP.eval p.w p.c r.u r.v)
    (Kz := KxP.eval p.w p.c) (M := YP.eval p.w p.c r.u r.v * XnP.eval p.w p.c r.u r.v)
    (K := KxP.eval p.w p.c)
    (X₃ := XP.eval p.w p.c (p.w * r.u) r.v)
    (Y₃ := -YP.eval p.w p.c (p.w * r.u) r.v - p.lam * p.a1 * XP.eval p.w p.c (p.w * r.u) r.v
      - p.lam ^ 3 * p.a3)
    (by (try simp only [X, Y]); linear_combination hxi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _) (by (try simp only [X, Y]); linear_combination (YP.eval p.w p.c r.u r.v) * hxi)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination -hy)
  rw [T_eq_scaled, show r.point = Point.some _ _ r.nonsingular from rfl, hsum]
  refine p.some_eq_some _ _ rfl ?_
  rw [negY_scaled]; simp only [mulU, Y]; field_simp [p.lam_ne_zero]; ring

/-- **Kummer equivariance**: `v ↦ ωv` adds `Q₀`. -/
theorem point_mulV : r.mulV.point = r.point + p.Q0 := by
  have hzi := P_zinv p.hw r.hu r.hv
  have hx := P_eqQx p.hw r.hu r.hv
  have hy := P_eqQy p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  obtain ⟨h₃, hsum⟩ := p.add_chord r.nonsingular p.Q0_scaled (Zn := ZnP.eval p.w p.c r.u r.v)
    (Kz := KzP.eval p.w p.c)
    (M := (YP.eval p.w p.c r.u r.v - zYq0.eval p.w p.c) * ZnP.eval p.w p.c r.u r.v)
    (K := KzP.eval p.w p.c)
    (X₃ := XP.eval p.w p.c r.u (p.w * r.v))
    (Y₃ := -YP.eval p.w p.c r.u (p.w * r.v) - p.lam * p.a1 * XP.eval p.w p.c r.u (p.w * r.v)
      - p.lam ^ 3 * p.a3)
    (by (try simp only [X, Y]); linear_combination hzi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _)
    (by (try simp only [X, Y]); linear_combination (YP.eval p.w p.c r.u r.v - zYq0.eval p.w p.c) * hzi)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination -hy)
  rw [Q0_eq_scaled, show r.point = Point.some _ _ r.nonsingular from rfl, hsum]
  refine p.some_eq_some _ _ rfl ?_
  rw [negY_scaled]; simp only [mulV, Y]; field_simp [p.lam_ne_zero]; ring

end PRoots

/-! ### The point `Q`: `3 • Q = Q₀` -/

/-- Cube roots `u³ = κ_u`, `v³ = κ_v` for the point `Q`. -/
structure QRoots where
  /-- The first cube root. -/
  u : F
  /-- The second cube root. -/
  v : F
  hu : u ^ 3 = kuQ.eval p.w p.c
  hv : v ^ 3 = kvQ.eval p.w p.c

namespace QRoots

variable {p} (r : p.QRoots)

/-- Scaled coordinate `X = λ² x`. -/
def X : F := XQ.eval p.w p.c r.u r.v
/-- Scaled coordinate `Y = λ³ y`. -/
def Y : F := YQ.eval p.w p.c r.u r.v

omit [DecidableEq F] in
theorem nonsingular : p.curve.toAffine.Nonsingular (r.X / p.lam ^ 2) (r.Y / p.lam ^ 3) := by
  rw [← equation_iff_nonsingular]
  refine p.equation_scaled ?_
  have h := Q_onCurve p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  simp only [X, Y]
  linear_combination h

/-- **The level-nine point** with coordinates `(X/λ², Y/λ³)`. -/
def point : p.curve.toAffine.Point := .some _ _ r.nonsingular

/-- Replacing `u` by `ωu`. -/
def mulU : p.QRoots :=
  ⟨p.w * r.u, r.v, by rw [mul_pow, p.w_cube, one_mul, r.hu], r.hv⟩
/-- Replacing `v` by `ωv`. -/
def mulV : p.QRoots :=
  ⟨r.u, p.w * r.v, r.hu, by rw [mul_pow, p.w_cube, one_mul, r.hv]⟩

theorem double_eq : ∃ h₃ : p.curve.toAffine.Nonsingular (XdblQ.eval p.w p.c r.u r.v / p.lam ^ 2)
      (p.curve.toAffine.negY (XdblQ.eval p.w p.c r.u r.v / p.lam ^ 2)
        (YdblQ.eval p.w p.c r.u r.v / p.lam ^ 3)),
    r.point + r.point = Point.some _ _ h₃ := by
  have ht := Q_tinv p.hw r.hu r.hv
  have hs := Q_slopeT p.hw r.hu r.hv
  have hx := Q_dblX p.hw r.hu r.hv
  have hy := Q_dblY p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  exact p.add_tangent r.nonsingular (Dn := DnQ.eval p.w p.c r.u r.v)
    (Kd := KdQ.eval p.w p.c) (M := MmuQ.eval p.w p.c r.u r.v) (K := KmuQ.eval p.w p.c)
    (X₃ := XdblQ.eval p.w p.c r.u r.v) (Y₃ := YdblQ.eval p.w p.c r.u r.v) (by (try simp only [X, Y]); linear_combination ht)
    (p.unitMonomial_ne_zero _ _ _ _) (p.unitMonomial_ne_zero _ _ _ _)
    (by (try simp only [X, Y]); linear_combination hs) (by (try simp only [X, Y]); linear_combination hx)
    (by (try simp only [X, Y]); linear_combination hy)

theorem chord_eq : ∃ h₃ : p.curve.toAffine.Nonsingular (XdblQ.eval p.w p.c r.u r.v / p.lam ^ 2)
      (p.curve.toAffine.negY (XdblQ.eval p.w p.c r.u r.v / p.lam ^ 2)
        (YdblQ.eval p.w p.c r.u r.v / p.lam ^ 3)),
    p.Q0 + -r.point = Point.some _ _ h₃ := by
  have hzi := Q_zinv p.hw r.hu r.hv
  have hs := Q_slopeC p.hw r.hu r.hv
  have hx := Q_chdX p.hw r.hu r.hv
  have hy := Q_chdY p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  have hneg : p.curve.toAffine.Nonsingular (r.X / p.lam ^ 2)
      ((-r.Y - p.lam * p.a1 * r.X - p.lam ^ 3 * p.a3) / p.lam ^ 3) := by
    rw [← negY_scaled]; exact (nonsingular_neg _ _).mpr r.nonsingular
  have hnegpt : -r.point = Point.some _ _ hneg := by
    rw [point, Point.neg_some]; exact p.some_eq_some _ _ rfl (negY_scaled _ _ _)
  rw [Q0_eq_scaled, hnegpt]
  exact p.add_chord p.Q0_scaled hneg (Zn := -ZnQ.eval p.w p.c r.u r.v)
    (Kz := KzQ.eval p.w p.c) (M := MellQ.eval p.w p.c r.u r.v) (K := KellQ.eval p.w p.c)
    (by (try simp only [X, Y]); linear_combination hzi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _) (by (try simp only [X, Y]); linear_combination hs)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination hy)

/-- **`3 • Q = Q₀`** in every fibre. -/
theorem three_nsmul : (3 : ℕ) • r.point = p.Q0 := by
  obtain ⟨h₃, hd⟩ := r.double_eq
  obtain ⟨h₃', hc⟩ := r.chord_eq
  have : r.point + r.point = p.Q0 - r.point := by
    rw [hd, sub_eq_add_neg, hc]
  rw [_root_.three_nsmul, ← add_assoc, this, sub_add_cancel]

/-- **Kummer equivariance**: `u ↦ ωu` adds `T`. -/
theorem point_mulU : r.mulU.point = r.point + p.T := by
  have hxi := Q_xinv p.hw r.hu r.hv
  have hx := Q_eqTx p.hw r.hu r.hv
  have hy := Q_eqTy p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  obtain ⟨h₃, hsum⟩ := p.add_chord r.nonsingular p.T_scaled (Zn := XnQ.eval p.w p.c r.u r.v)
    (Kz := KxQ.eval p.w p.c) (M := YQ.eval p.w p.c r.u r.v * XnQ.eval p.w p.c r.u r.v)
    (K := KxQ.eval p.w p.c)
    (X₃ := XQ.eval p.w p.c (p.w * r.u) r.v)
    (Y₃ := -YQ.eval p.w p.c (p.w * r.u) r.v - p.lam * p.a1 * XQ.eval p.w p.c (p.w * r.u) r.v
      - p.lam ^ 3 * p.a3)
    (by (try simp only [X, Y]); linear_combination hxi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _) (by (try simp only [X, Y]); linear_combination (YQ.eval p.w p.c r.u r.v) * hxi)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination -hy)
  rw [T_eq_scaled, show r.point = Point.some _ _ r.nonsingular from rfl, hsum]
  refine p.some_eq_some _ _ rfl ?_
  rw [negY_scaled]; simp only [mulU, Y]; field_simp [p.lam_ne_zero]; ring

/-- **Kummer equivariance**: `v ↦ ωv` adds `Q₀`. -/
theorem point_mulV : r.mulV.point = r.point + p.Q0 := by
  have hzi := Q_zinv p.hw r.hu r.hv
  have hx := Q_eqQx p.hw r.hu r.hv
  have hy := Q_eqQy p.hw r.hu r.hv
  simp only [zA1_eval, zA3_eval] at *
  obtain ⟨h₃, hsum⟩ := p.add_chord r.nonsingular p.Q0_scaled (Zn := ZnQ.eval p.w p.c r.u r.v)
    (Kz := KzQ.eval p.w p.c)
    (M := (YQ.eval p.w p.c r.u r.v - zYq0.eval p.w p.c) * ZnQ.eval p.w p.c r.u r.v)
    (K := KzQ.eval p.w p.c)
    (X₃ := XQ.eval p.w p.c r.u (p.w * r.v))
    (Y₃ := -YQ.eval p.w p.c r.u (p.w * r.v) - p.lam * p.a1 * XQ.eval p.w p.c r.u (p.w * r.v)
      - p.lam ^ 3 * p.a3)
    (by (try simp only [X, Y]); linear_combination hzi) (p.unitMonomial_ne_zero _ _ _ _)
    (p.unitMonomial_ne_zero _ _ _ _)
    (by (try simp only [X, Y]); linear_combination (YQ.eval p.w p.c r.u r.v - zYq0.eval p.w p.c) * hzi)
    (by (try simp only [X, Y]); linear_combination hx) (by (try simp only [X, Y]); linear_combination -hy)
  rw [Q0_eq_scaled, show r.point = Point.some _ _ r.nonsingular from rfl, hsum]
  refine p.some_eq_some _ _ rfl ?_
  rw [negY_scaled]; simp only [mulV, Y]; field_simp [p.lam_ne_zero]; ring

end QRoots
end FieldParams

end StandardModularLevelNine
end VasiuICM
