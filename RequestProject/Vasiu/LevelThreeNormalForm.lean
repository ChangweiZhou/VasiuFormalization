import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

/-!
# Deuring normal form of a marked level-three Weierstrass curve over an arbitrary ring

This module proves the *local algebraic* input of the functor-of-points universal
property of the fine level-three modular scheme: over an **arbitrary** commutative
ring `A` (no field, no reducedness, no connectedness assumption), a Weierstrass
curve `W` carrying two marked affine points

* `P = (x₁, y₁)` of exact order three,
* `Q = (x₂, y₂)` of exact order three with `x₂ - x₁` invertible,

admits a change of variables bringing it to the shape

`Y² + (3C - 1) X Y + (-3C² - B - 3BC) Y = X³`,  `P ↦ (0,0)`, `Q ↦ (C, B + C)`,

for elements `B, C ∈ A` with `C` invertible and `3B² + 3BC + C² = 0` — the
relation which, after inverting `C`, is exactly `B³ = (B + C)³`.

Nothing here presupposes a normalization, a classifying map, or an isomorphism to
the universal family: the change of variables and the pair `(B, C)` are
*constructed* from `(W, P, Q)`.

## Order three, without divisions

Being of exact order three is expressed by the denominator-free identity
`IsOrderThree`, which says that the `x`-coordinate of `2P` computed by the
duplication formula equals the `x`-coordinate of `P`, cleared of the tangent
denominator.  Together with invertibility of the tangent denominator (`P` is
nowhere two-torsion) this is the ring-theoretic form of `2P = -P`.

## Main declarations

* `VasiuICM.LevelThreeNormalForm.MarkedLevelThree`: the marked data over `A`;
* `VasiuICM.LevelThreeNormalForm.MarkedLevelThree.normalize`: the constructed
  change of variables;
* `VasiuICM.LevelThreeNormalForm.MarkedLevelThree.normalize_smul`,
  `normalize_first`, `normalize_second`: the resulting normal form and the images
  of the two marked points;
* `VasiuICM.LevelThreeNormalForm.MarkedLevelThree.paramRel`,
  `paramC_isUnit`, `param_a3_isUnit`, `param_smooth_isUnit`: the relations and
  invertibilities satisfied by the constructed parameters.
-/

namespace VasiuICM
namespace LevelThreeNormalForm

open WeierstrassCurve

variable {A : Type*} [CommRing A]

/-! ## Coordinates under a change of variables -/

/-- The `x`-coordinate of a point after the change of variables `V`. -/
def vcX (V : VariableChange A) (x : A) : A := ((V.u⁻¹ : Aˣ) : A) ^ 2 * (x - V.r)

/-- The `y`-coordinate of a point after the change of variables `V`. -/
def vcY (V : VariableChange A) (x y : A) : A :=
  ((V.u⁻¹ : Aˣ) : A) ^ 3 * (y - V.s * (x - V.r) - V.t)

theorem vcX_mul (V V' : VariableChange A) (x : A) :
    vcX (V * V') x = vcX V (vcX V' x) := by
  have h : ((V'.u⁻¹ : Aˣ) : A) * ((V'.u : Aˣ) : A) = 1 := by
    simp
  simp only [vcX, VariableChange.mul_def, mul_inv, Units.val_mul]
  set a := ((V.u⁻¹ : Aˣ) : A)
  set p := ((V'.u⁻¹ : Aˣ) : A)
  set q := ((V'.u : Aˣ) : A)
  linear_combination (-(a ^ 2 * V.r * (p * q + 1))) * h

theorem vcY_mul (V V' : VariableChange A) (x y : A) :
    vcY (V * V') x y = vcY V (vcX V' x) (vcY V' x y) := by
  have h : ((V'.u⁻¹ : Aˣ) : A) * ((V'.u : Aˣ) : A) = 1 := by
    simp
  simp only [vcY, vcX, VariableChange.mul_def, mul_inv, Units.val_mul]
  set a := ((V.u⁻¹ : Aˣ) : A)
  set p := ((V'.u⁻¹ : Aˣ) : A)
  set q := ((V'.u : Aˣ) : A)
  linear_combination
    (-(a ^ 3 * V.t * (p ^ 2 * q ^ 2 + p * q + 1))
      - a ^ 3 * V.s * p ^ 2 * (x - V'.r)
      + a ^ 3 * V.s * V.r * (p ^ 2 * q ^ 2 + p * q + 1)) * h

/-! ## The Weierstrass equation and the order-three condition, without divisions -/

/-- `(x, y)` lies on the affine Weierstrass curve `W`. -/
def OnCurve (W : WeierstrassCurve A) (x y : A) : Prop :=
  y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆

theorem onCurve_iff (W : WeierstrassCurve A) (x y : A) :
    W.toAffine.Equation x y ↔ OnCurve W x y :=
  WeierstrassCurve.Affine.equation_iff x y

/-- The tangent denominator `2y + a₁x + a₃` at `(x, y)`; it is invertible exactly
when `(x, y)` is nowhere two-torsion. -/
def tangentDen (W : WeierstrassCurve A) (x y : A) : A := 2 * y + W.a₁ * x + W.a₃

/-- The tangent numerator `3x² + 2a₂x + a₄ - a₁y` at `(x, y)`. -/
def tangentNum (W : WeierstrassCurve A) (x y : A) : A :=
  3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y

/-- The denominator-free form of `2·(x,y) = -(x,y)`: the duplication formula
returns the same `x`-coordinate. -/
def IsOrderThree (W : WeierstrassCurve A) (x y : A) : Prop :=
  tangentNum W x y ^ 2 + W.a₁ * tangentNum W x y * tangentDen W x y
    = (W.a₂ + 3 * x) * tangentDen W x y ^ 2

theorem onCurve_vc (W : WeierstrassCurve A) (V : VariableChange A) {x y : A}
    (h : OnCurve W x y) : OnCurve (V • W) (vcX V x) (vcY V x y) := by
  simp only [OnCurve] at h ⊢
  simp only [vcX, vcY, variableChange_def]
  linear_combination ((V.u⁻¹ : Aˣ) : A) ^ 6 * h

theorem tangentDen_vc (W : WeierstrassCurve A) (V : VariableChange A) (x y : A) :
    tangentDen (V • W) (vcX V x) (vcY V x y)
      = ((V.u⁻¹ : Aˣ) : A) ^ 3 * tangentDen W x y := by
  simp only [tangentDen, vcX, vcY, variableChange_def]; ring

theorem tangentNum_vc (W : WeierstrassCurve A) (V : VariableChange A) (x y : A) :
    tangentNum (V • W) (vcX V x) (vcY V x y)
      = ((V.u⁻¹ : Aˣ) : A) ^ 4 * (tangentNum W x y - V.s * tangentDen W x y) := by
  simp only [tangentNum, tangentDen, vcX, vcY, variableChange_def]; ring

/-- **The order-three condition is a change-of-variables invariant.** -/
theorem isOrderThree_vc (W : WeierstrassCurve A) (V : VariableChange A) {x y : A}
    (h : IsOrderThree W x y) : IsOrderThree (V • W) (vcX V x) (vcY V x y) := by
  simp only [IsOrderThree] at h ⊢
  rw [tangentDen_vc, tangentNum_vc, variableChange_a₁, variableChange_a₂]
  simp only [vcX]
  linear_combination ((V.u⁻¹ : Aˣ) : A) ^ 8 * h

/-! ## The shear parameter -/

/-- The tangent slope at `(x, y)`, available whenever the tangent denominator is
invertible. -/
noncomputable def shear (W : WeierstrassCurve A) (x y : A)
    (hd : IsUnit (tangentDen W x y)) : A :=
  ((hd.unit⁻¹ : Aˣ) : A) * tangentNum W x y

theorem shear_spec (W : WeierstrassCurve A) (x y : A) (hd : IsUnit (tangentDen W x y)) :
    tangentDen W x y * shear W x y hd = tangentNum W x y := by
  have h : tangentDen W x y * ((hd.unit⁻¹ : Aˣ) : A) = 1 := by simp [hd.mul_val_inv]
  rw [shear, ← mul_assoc, h, one_mul]

theorem shear_sq (W : WeierstrassCurve A) (x y : A) (hd : IsUnit (tangentDen W x y))
    (h3 : IsOrderThree W x y) :
    shear W x y hd ^ 2 + W.a₁ * shear W x y hd - W.a₂ - 3 * x = 0 := by
  have hspec := shear_spec W x y hd
  refine (hd.pow 2).mul_right_eq_zero.mp ?_
  simp only [IsOrderThree] at h3
  linear_combination
    (tangentDen W x y * shear W x y hd + tangentNum W x y + W.a₁ * tangentDen W x y) * hspec
      + h3

/-! ## The normal form `y² + a₁xy + a₃y = x³` -/

/-- The Weierstrass curve `y² + a₁xy + a₃y = x³`. -/
def normalForm (a1 a3 : A) : WeierstrassCurve A := ⟨a1, 0, a3, 0, 0⟩

@[simp] theorem normalForm_a₁ (a1 a3 : A) : (normalForm a1 a3).a₁ = a1 := rfl
@[simp] theorem normalForm_a₂ (a1 a3 : A) : (normalForm a1 a3).a₂ = 0 := rfl
@[simp] theorem normalForm_a₃ (a1 a3 : A) : (normalForm a1 a3).a₃ = a3 := rfl
@[simp] theorem normalForm_a₄ (a1 a3 : A) : (normalForm a1 a3).a₄ = 0 := rfl
@[simp] theorem normalForm_a₆ (a1 a3 : A) : (normalForm a1 a3).a₆ = 0 := rfl

theorem normalForm_Δ (a1 a3 : A) :
    (normalForm a1 a3).Δ = a3 ^ 3 * (a1 ^ 3 - 27 * a3) := by
  simp only [normalForm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-! ## Translating and shearing a marked point to the origin -/

/-- The change of variables moving `(x₁, y₁)` to the origin and making the tangent
there horizontal. -/
noncomputable def transV (W : WeierstrassCurve A) (x₁ y₁ : A)
    (hd : IsUnit (tangentDen W x₁ y₁)) : VariableChange A :=
  ⟨1, x₁, shear W x₁ y₁ hd, y₁⟩

theorem transV_smul (W : WeierstrassCurve A) (x₁ y₁ : A) (hd : IsUnit (tangentDen W x₁ y₁))
    (heq : OnCurve W x₁ y₁) (h3 : IsOrderThree W x₁ y₁) :
    transV W x₁ y₁ hd • W
      = normalForm (W.a₁ + 2 * shear W x₁ y₁ hd) (tangentDen W x₁ y₁) := by
  have hsq := shear_sq W x₁ y₁ hd h3
  have hspec := shear_spec W x₁ y₁ hd
  simp only [tangentDen, tangentNum] at hspec
  simp only [OnCurve] at heq
  have e1 : (transV W x₁ y₁ hd • W).a₁ = W.a₁ + 2 * shear W x₁ y₁ hd := by
    simp only [transV, variableChange_a₁, inv_one, Units.val_one, one_mul]
  have e2 : (transV W x₁ y₁ hd • W).a₂ = 0 := by
    simp only [transV, variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hsq
  have e3 : (transV W x₁ y₁ hd • W).a₃ = tangentDen W x₁ y₁ := by
    simp only [transV, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, tangentDen]
    ring
  have e4 : (transV W x₁ y₁ hd • W).a₄ = 0 := by
    simp only [transV, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hspec
  have e6 : (transV W x₁ y₁ hd • W).a₆ = 0 := by
    simp only [transV, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  exact WeierstrassCurve.ext e1 e2 e3 e4 e6

theorem transV_x (W : WeierstrassCurve A) (x₁ y₁ x : A) (hd : IsUnit (tangentDen W x₁ y₁)) :
    vcX (transV W x₁ y₁ hd) x = x - x₁ := by simp [vcX, transV]

theorem transV_y (W : WeierstrassCurve A) (x₁ y₁ x y : A)
    (hd : IsUnit (tangentDen W x₁ y₁)) :
    vcY (transV W x₁ y₁ hd) x y = y - shear W x₁ y₁ hd * (x - x₁) - y₁ := by
  simp [vcY, transV]

/-! ## Normalized marked data and the scaling parameter -/

/-- A curve already in normal form `y² + a₁xy + a₃y = x³` together with a marked
point of order three whose `x`-coordinate is invertible, i.e. a marked point
independent of the origin. -/
structure NormalMarked (A : Type*) [CommRing A] where
  /-- the `a₁` coefficient -/
  a1 : A
  /-- the `a₃` coefficient -/
  a3 : A
  /-- the `x`-coordinate of the second marked point -/
  X : A
  /-- the `y`-coordinate of the second marked point -/
  Y : A
  /-- `3` is invertible -/
  three_isUnit : IsUnit (3 : A)
  /-- the second marked point is independent of the origin -/
  X_isUnit : IsUnit X
  /-- the second marked point is nowhere two-torsion -/
  tangent_isUnit : IsUnit (tangentDen (normalForm a1 a3) X Y)
  /-- the second marked point lies on the curve -/
  onCurve : OnCurve (normalForm a1 a3) X Y
  /-- the second marked point has order three -/
  orderThree : IsOrderThree (normalForm a1 a3) X Y

namespace NormalMarked

variable (D : NormalMarked A)

/-- The scaling parameter: the tangent slope at the second marked point. -/
noncomputable def u : A := shear (normalForm D.a1 D.a3) D.X D.Y D.tangent_isUnit

theorem u_spec : (2 * D.Y + D.a1 * D.X + D.a3) * D.u = 3 * D.X ^ 2 - D.a1 * D.Y := by
  have h := shear_spec (normalForm D.a1 D.a3) D.X D.Y D.tangent_isUnit
  simp only [tangentDen, tangentNum, normalForm_a₁, normalForm_a₂, normalForm_a₃,
    normalForm_a₄] at h
  simp only [u]
  linear_combination h

theorem u_sq : D.u ^ 2 + D.a1 * D.u = 3 * D.X := by
  have h := shear_sq (normalForm D.a1 D.a3) D.X D.Y D.tangent_isUnit D.orderThree
  simp only [normalForm_a₁, normalForm_a₂] at h
  simp only [u]
  linear_combination h

theorem u_isUnit : IsUnit D.u := by
  have h : D.u * (D.u + D.a1) = 3 * D.X := by linear_combination D.u_sq
  refine isUnit_of_mul_isUnit_left (y := D.u + D.a1) ?_
  rw [h]
  exact D.three_isUnit.mul D.X_isUnit

/-- The inverse of the scaling parameter. -/
noncomputable def w : A := ((D.u_isUnit.unit⁻¹ : Aˣ) : A)

theorem w_mul_u : D.w * D.u = 1 := by
  simp [w, D.u_isUnit.val_inv_mul]

theorem w_isUnit : IsUnit D.w := Units.isUnit _

/-- The constructed parameter `C`. -/
noncomputable def Cc : A := D.w ^ 2 * D.X

/-- The constructed parameter `B`. -/
noncomputable def Bb : A := D.w ^ 3 * D.Y - D.w ^ 2 * D.X

theorem X_eq : D.X = D.u ^ 2 * D.Cc := by
  have h := D.w_mul_u
  simp only [Cc]
  linear_combination (-(D.w * D.u) - 1) * D.X * h

theorem Y_eq : D.Y = D.u ^ 3 * (D.Bb + D.Cc) := by
  have h := D.w_mul_u
  simp only [Bb, Cc]
  linear_combination (-(D.w ^ 2 * D.u ^ 2) - D.w * D.u - 1) * D.Y * h

theorem Cc_isUnit : IsUnit D.Cc := (D.w_isUnit.pow 2).mul D.X_isUnit

theorem a1_eq : D.a1 = D.u * (3 * D.Cc - 1) := by
  refine D.u_isUnit.mul_left_cancel ?_
  linear_combination D.u_sq + 3 * D.X_eq

theorem a3_eq : D.a3 = D.u ^ 3 * (-3 * D.Cc ^ 2 - D.Bb - 3 * D.Bb * D.Cc) := by
  have hspec := D.u_spec
  rw [D.a1_eq, D.X_eq, D.Y_eq] at hspec
  refine D.u_isUnit.mul_left_cancel ?_
  linear_combination hspec

/-- **The defining relation of the fine level-three base.** -/
theorem rel : 3 * D.Bb ^ 2 + 3 * D.Bb * D.Cc + D.Cc ^ 2 = 0 := by
  have hc := D.onCurve
  simp only [OnCurve, normalForm_a₁, normalForm_a₂, normalForm_a₃, normalForm_a₄,
    normalForm_a₆] at hc
  rw [D.a1_eq, D.a3_eq, D.X_eq, D.Y_eq] at hc
  refine ((D.u_isUnit.pow 6).mul D.Cc_isUnit).mul_right_eq_zero.mp ?_
  linear_combination -hc

/-- The rescaling change of variables. -/
noncomputable def scaleV : VariableChange A := ⟨D.u_isUnit.unit, 0, 0, 0⟩

@[simp] theorem scaleV_u_inv : ((D.scaleV.u⁻¹ : Aˣ) : A) = D.w := rfl

@[simp] theorem scaleV_r : D.scaleV.r = 0 := rfl

@[simp] theorem scaleV_s : D.scaleV.s = 0 := rfl

@[simp] theorem scaleV_t : D.scaleV.t = 0 := rfl

theorem scaleV_smul :
    D.scaleV • normalForm D.a1 D.a3
      = normalForm (3 * D.Cc - 1) (-3 * D.Cc ^ 2 - D.Bb - 3 * D.Bb * D.Cc) := by
  have hwu := D.w_mul_u
  have e1 : (D.scaleV • normalForm D.a1 D.a3).a₁ = 3 * D.Cc - 1 := by
    simp only [variableChange_a₁, normalForm_a₁, scaleV_u_inv, scaleV_s, mul_zero, add_zero]
    rw [D.a1_eq]
    linear_combination (3 * D.Cc - 1) * hwu
  have e2 : (D.scaleV • normalForm D.a1 D.a3).a₂ = 0 := by
    simp only [variableChange_a₂, normalForm_a₁, normalForm_a₂, scaleV_u_inv, scaleV_r,
      scaleV_s]
    ring
  have e3 : (D.scaleV • normalForm D.a1 D.a3).a₃
      = -3 * D.Cc ^ 2 - D.Bb - 3 * D.Bb * D.Cc := by
    simp only [variableChange_a₃, normalForm_a₁, normalForm_a₃, scaleV_u_inv, scaleV_r,
      scaleV_t, zero_mul, mul_zero, add_zero]
    rw [D.a3_eq]
    linear_combination
      ((-3 * D.Cc ^ 2 - D.Bb - 3 * D.Bb * D.Cc) *
        (D.w ^ 2 * D.u ^ 2 + D.w * D.u + 1)) * hwu
  have e4 : (D.scaleV • normalForm D.a1 D.a3).a₄ = 0 := by
    simp only [variableChange_a₄, normalForm_a₁, normalForm_a₂, normalForm_a₃,
      normalForm_a₄, scaleV_u_inv, scaleV_r, scaleV_s, scaleV_t]
    ring
  have e6 : (D.scaleV • normalForm D.a1 D.a3).a₆ = 0 := by
    simp only [variableChange_a₆, normalForm_a₁, normalForm_a₂, normalForm_a₃,
      normalForm_a₄, normalForm_a₆, scaleV_u_inv, scaleV_r, scaleV_t]
    ring
  exact WeierstrassCurve.ext e1 e2 e3 e4 e6

theorem scaleV_X : vcX D.scaleV D.X = D.Cc := by
  simp only [vcX, scaleV_u_inv, scaleV_r, sub_zero]
  rfl

theorem scaleV_Y : vcY D.scaleV D.X D.Y = D.Bb + D.Cc := by
  simp only [vcY, scaleV_u_inv, scaleV_r, scaleV_s, scaleV_t, sub_zero, Bb, Cc]
  ring

theorem scaleV_zero_X : vcX D.scaleV 0 = 0 := by
  simp only [vcX, scaleV_u_inv, scaleV_r, sub_zero, mul_zero]

theorem scaleV_zero_Y : vcY D.scaleV 0 0 = 0 := by
  simp only [vcY, scaleV_u_inv, scaleV_r, scaleV_s, scaleV_t, sub_zero, mul_zero]

end NormalMarked

/-! ## Marked level-three data over an arbitrary ring -/

/-- A Weierstrass curve over `A` with two marked affine points of exact order
three whose `x`-coordinates differ by a unit: the ring-theoretic form of a full
level-three basis of the three-torsion. -/
structure MarkedLevelThree (A : Type*) [CommRing A] where
  /-- the Weierstrass curve -/
  W : WeierstrassCurve A
  /-- the `x`-coordinate of the first marked point -/
  x₁ : A
  /-- the `y`-coordinate of the first marked point -/
  y₁ : A
  /-- the `x`-coordinate of the second marked point -/
  x₂ : A
  /-- the `y`-coordinate of the second marked point -/
  y₂ : A
  /-- `3` is invertible on the base -/
  three_isUnit : IsUnit (3 : A)
  /-- the curve is elliptic -/
  delta_isUnit : IsUnit W.Δ
  /-- the first marked point lies on the curve -/
  onCurve₁ : OnCurve W x₁ y₁
  /-- the second marked point lies on the curve -/
  onCurve₂ : OnCurve W x₂ y₂
  /-- the first marked point is nowhere two-torsion -/
  tangent₁_isUnit : IsUnit (tangentDen W x₁ y₁)
  /-- the second marked point is nowhere two-torsion -/
  tangent₂_isUnit : IsUnit (tangentDen W x₂ y₂)
  /-- the two marked points are independent -/
  xsub_isUnit : IsUnit (x₂ - x₁)
  /-- the first marked point has order three -/
  orderThree₁ : IsOrderThree W x₁ y₁
  /-- the second marked point has order three -/
  orderThree₂ : IsOrderThree W x₂ y₂

namespace MarkedLevelThree

variable (M : MarkedLevelThree A)

/-- The translating and shearing change of variables attached to the first marked
point. -/
noncomputable def firstV : VariableChange A :=
  transV M.W M.x₁ M.y₁ M.tangent₁_isUnit

theorem firstV_smul :
    M.firstV • M.W
      = normalForm (M.W.a₁ + 2 * shear M.W M.x₁ M.y₁ M.tangent₁_isUnit)
          (tangentDen M.W M.x₁ M.y₁) :=
  transV_smul M.W M.x₁ M.y₁ M.tangent₁_isUnit M.onCurve₁ M.orderThree₁

/-- The normalized marked data obtained from `M`. -/
noncomputable def normalData : NormalMarked A where
  a1 := M.W.a₁ + 2 * shear M.W M.x₁ M.y₁ M.tangent₁_isUnit
  a3 := tangentDen M.W M.x₁ M.y₁
  X := vcX M.firstV M.x₂
  Y := vcY M.firstV M.x₂ M.y₂
  three_isUnit := M.three_isUnit
  X_isUnit := by
    rw [firstV, transV_x]
    exact M.xsub_isUnit
  tangent_isUnit := by
    rw [← M.firstV_smul, tangentDen_vc]
    refine IsUnit.mul ?_ M.tangent₂_isUnit
    exact (Units.isUnit _).pow 3
  onCurve := by
    rw [← M.firstV_smul]
    exact onCurve_vc M.W M.firstV M.onCurve₂
  orderThree := by
    rw [← M.firstV_smul]
    exact isOrderThree_vc M.W M.firstV M.orderThree₂

@[simp] theorem normalData_a1 :
    M.normalData.a1 = M.W.a₁ + 2 * shear M.W M.x₁ M.y₁ M.tangent₁_isUnit := rfl

@[simp] theorem normalData_a3 : M.normalData.a3 = tangentDen M.W M.x₁ M.y₁ := rfl

@[simp] theorem normalData_X : M.normalData.X = vcX M.firstV M.x₂ := rfl

@[simp] theorem normalData_Y : M.normalData.Y = vcY M.firstV M.x₂ M.y₂ := rfl

/-- The constructed parameter `C`. -/
noncomputable def paramC : A := M.normalData.Cc

/-- The constructed parameter `B`. -/
noncomputable def paramB : A := M.normalData.Bb

/-- **The constructed change of variables** normalizing `(W, P, Q)`. -/
noncomputable def normalize : VariableChange A := M.normalData.scaleV * M.firstV

/-- **The normal form of the marked curve.**  The change of variables constructed
from the marked data brings the curve into the universal shape with parameters
`B` and `C`. -/
theorem normalize_smul :
    M.normalize • M.W
      = normalForm (3 * M.paramC - 1)
          (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) := by
  rw [normalize, ← smul_smul, M.firstV_smul]
  have h : normalForm (M.W.a₁ + 2 * shear M.W M.x₁ M.y₁ M.tangent₁_isUnit)
      (tangentDen M.W M.x₁ M.y₁) = normalForm M.normalData.a1 M.normalData.a3 := rfl
  rw [h, M.normalData.scaleV_smul]
  rfl

/-- **The first marked point becomes the origin.** -/
theorem normalize_first : vcX M.normalize M.x₁ = 0 ∧ vcY M.normalize M.x₁ M.y₁ = 0 := by
  constructor
  · rw [normalize, vcX_mul, firstV, transV_x, sub_self]
    exact M.normalData.scaleV_zero_X
  · rw [normalize, vcY_mul, firstV, transV_x, transV_y, sub_self]
    simpa using! M.normalData.scaleV_zero_Y

/-- **The second marked point becomes `(C, B + C)`.** -/
theorem normalize_second :
    vcX M.normalize M.x₂ = M.paramC ∧ vcY M.normalize M.x₂ M.y₂ = M.paramB + M.paramC := by
  constructor
  · rw [normalize, vcX_mul]
    exact M.normalData.scaleV_X
  · rw [normalize, vcY_mul]
    exact M.normalData.scaleV_Y

/-- **The defining relation of the fine level-three base holds for the constructed
parameters.** -/
theorem paramRel : 3 * M.paramB ^ 2 + 3 * M.paramB * M.paramC + M.paramC ^ 2 = 0 :=
  M.normalData.rel

theorem paramC_isUnit : IsUnit M.paramC := M.normalData.Cc_isUnit

/-- The cube relation `B³ = (B + C)³` of the fine level-three base. -/
theorem paramCube : M.paramB ^ 3 = (M.paramB + M.paramC) ^ 3 := by
  have h := M.paramRel
  linear_combination (-M.paramC) * h

theorem normalize_delta_isUnit : IsUnit (M.normalize • M.W).Δ := by
  rw [variableChange_Δ]
  exact ((Units.isUnit _).pow 12).mul M.delta_isUnit

theorem param_a3_isUnit :
    IsUnit (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) := by
  have h := M.normalize_delta_isUnit
  rw [M.normalize_smul, normalForm_Δ] at h
  have h3 : IsUnit ((-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) ^ 3) :=
    isUnit_of_mul_isUnit_left h
  refine isUnit_of_mul_isUnit_left
    (y := (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) ^ 2) ?_
  rw [show (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC)
      * (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) ^ 2
      = (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) ^ 3 by ring]
  exact h3

theorem param_smooth_isUnit :
    IsUnit ((3 * M.paramC - 1) ^ 3
      - 27 * (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC)) := by
  have h := M.normalize_delta_isUnit
  rw [M.normalize_smul, normalForm_Δ] at h
  exact isUnit_of_mul_isUnit_right h

/-! ## Rigidity: the normalization and its parameters are unique -/

section Rigidity

variable {V : VariableChange A} {B C : A}

theorem eq_r_of_normalize (h1x : vcX V M.x₁ = 0) : V.r = M.x₁ := by
  have h : M.x₁ - V.r = 0 :=
    ((Units.isUnit (V.u⁻¹)).pow 2).mul_right_eq_zero.mp h1x
  exact (sub_eq_zero.mp h).symm

theorem eq_t_of_normalize (h1x : vcX V M.x₁ = 0) (h1y : vcY V M.x₁ M.y₁ = 0) :
    V.t = M.y₁ := by
  have hr := M.eq_r_of_normalize h1x
  have h : M.y₁ - V.s * (M.x₁ - V.r) - V.t = 0 :=
    ((Units.isUnit (V.u⁻¹)).pow 3).mul_right_eq_zero.mp h1y
  rw [hr, sub_self, mul_zero, sub_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem eq_s_of_normalize (h1x : vcX V M.x₁ = 0) (h1y : vcY V M.x₁ M.y₁ = 0)
    (hW : V • M.W = normalForm (3 * C - 1) (-3 * C ^ 2 - B - 3 * B * C)) :
    V.s = shear M.W M.x₁ M.y₁ M.tangent₁_isUnit := by
  have hr := M.eq_r_of_normalize h1x
  have ht := M.eq_t_of_normalize h1x h1y
  have h4 : (V • M.W).a₄ = 0 := by rw [hW]; rfl
  rw [variableChange_a₄] at h4
  have h : M.W.a₄ - V.s * M.W.a₃ + 2 * V.r * M.W.a₂ - (V.t + V.r * V.s) * M.W.a₁
      + 3 * V.r ^ 2 - 2 * V.s * V.t = 0 :=
    ((Units.isUnit (V.u⁻¹)).pow 4).mul_right_eq_zero.mp h4
  rw [hr, ht] at h
  have hspec := shear_spec M.W M.x₁ M.y₁ M.tangent₁_isUnit
  simp only [tangentDen, tangentNum] at hspec ⊢
  refine M.tangent₁_isUnit.mul_left_cancel ?_
  simp only [tangentDen]
  linear_combination -hspec - h

/-- **Rigidity of the normalization.**  Any change of variables putting the marked
data in the universal shape is the constructed one, and its parameters are the
constructed parameters. -/
theorem normalize_unique (h1x : vcX V M.x₁ = 0) (h1y : vcY V M.x₁ M.y₁ = 0)
    (h2x : vcX V M.x₂ = C) (h2y : vcY V M.x₂ M.y₂ = B + C)
    (hW : V • M.W = normalForm (3 * C - 1) (-3 * C ^ 2 - B - 3 * B * C)) :
    V = M.normalize ∧ C = M.paramC ∧ B = M.paramB := by
  set D := M.normalData with hD
  have hr := M.eq_r_of_normalize h1x
  have ht := M.eq_t_of_normalize h1x h1y
  have hs := M.eq_s_of_normalize h1x h1y hW
  set z := ((V.u⁻¹ : Aˣ) : A) with hz
  set v := ((V.u : Aˣ) : A) with hv
  have hzv : z * v = 1 := by
    simp [hz, hv]
  -- the four substitution identities
  have hX : D.X = M.x₂ - M.x₁ := by
    show vcX M.firstV M.x₂ = _
    rw [firstV, transV_x]
  have hY : D.Y = M.y₂ - shear M.W M.x₁ M.y₁ M.tangent₁_isUnit * (M.x₂ - M.x₁) - M.y₁ := by
    show vcY M.firstV M.x₂ M.y₂ = _
    rw [firstV, transV_y]
  have ha1 : z * D.a1 = 3 * C - 1 := by
    have h1 : (V • M.W).a₁ = 3 * C - 1 := by rw [hW]; rfl
    rw [variableChange_a₁] at h1
    rw [show D.a1 = M.W.a₁ + 2 * shear M.W M.x₁ M.y₁ M.tangent₁_isUnit from rfl, ← hs]
    exact h1
  have ha3 : z ^ 3 * D.a3 = -3 * C ^ 2 - B - 3 * B * C := by
    have h3 : (V • M.W).a₃ = -3 * C ^ 2 - B - 3 * B * C := by rw [hW]; rfl
    rw [variableChange_a₃] at h3
    rw [show D.a3 = tangentDen M.W M.x₁ M.y₁ from rfl]
    simp only [tangentDen]
    rw [hr, ht] at h3
    linear_combination h3
  have hCe : z ^ 2 * D.X = C := by
    rw [hX]
    rw [vcX, hr] at h2x
    exact h2x
  have hBe : z ^ 3 * D.Y = B + C := by
    rw [hY]
    rw [vcY, hr, ht, hs] at h2y
    exact h2y
  -- the scaling parameter is forced
  have hXv : D.X = v ^ 2 * C := by
    linear_combination (-(D.X * (z * v + 1))) * hzv + v ^ 2 * hCe
  have hYv : D.Y = v ^ 3 * (B + C) := by
    linear_combination (-(D.Y * ((z * v) ^ 2 + z * v + 1))) * hzv + v ^ 3 * hBe
  have ha1v : D.a1 = v * (3 * C - 1) := by
    linear_combination (-D.a1) * hzv + v * ha1
  have ha3v : D.a3 = v ^ 3 * (-3 * C ^ 2 - B - 3 * B * C) := by
    linear_combination (-(D.a3 * ((z * v) ^ 2 + z * v + 1))) * hzv + v ^ 3 * ha3
  have hdQ : (2 * D.Y + D.a1 * D.X + D.a3) * v = 3 * D.X ^ 2 - D.a1 * D.Y := by
    rw [hXv, hYv, ha1v, ha3v]; ring
  have hdQu : IsUnit (2 * D.Y + D.a1 * D.X + D.a3) := D.tangent_isUnit
  have huv : D.u = v := by
    refine hdQu.mul_left_cancel ?_
    rw [D.u_spec, hdQ]
  have hzw : z = D.w := by
    have hwv : D.w * v = 1 := by rw [← huv]; exact D.w_mul_u
    calc z = z * (D.w * v) := by rw [hwv, mul_one]
      _ = (z * v) * D.w := by ring
      _ = D.w := by rw [hzv, one_mul]
  have hC : C = M.paramC := by
    show C = D.w ^ 2 * D.X
    rw [← hzw]
    exact hCe.symm
  have hB : B = M.paramB := by
    show B = D.w ^ 3 * D.Y - D.w ^ 2 * D.X
    rw [← hzw]
    linear_combination -hBe + hCe
  refine ⟨?_, hC, hB⟩
  have hueq : V.u = D.u_isUnit.unit := by
    refine Units.ext ?_
    rw [D.u_isUnit.unit_spec, huv]
  have hnorm : M.normalize
      = ⟨D.u_isUnit.unit, M.x₁, shear M.W M.x₁ M.y₁ M.tangent₁_isUnit, M.y₁⟩ := by
    rw [normalize, NormalMarked.scaleV, firstV, transV, VariableChange.mul_def]
    refine VariableChange.ext ?_ ?_ ?_ ?_ <;> simp
  rw [hnorm]
  refine VariableChange.ext hueq hr hs ht

end Rigidity

end MarkedLevelThree

end LevelThreeNormalForm
end VasiuICM
