import RequestProject.Vasiu.StandardModularFineLevelThreeTorsion
import RequestProject.Vasiu.StandardModularFineLevelThreeFibreSections

/-!
# Field-valued classification: Deuring normal form and parameter rigidity

## Scope, stated first

Everything in this module is a statement about **field-valued points**: a
field `K` of characteristic zero, an elliptic curve over `K`, and two of its
`K`-rational three-torsion points.  Nothing here is a scheme-valued
(functor-of-points) statement, and in particular:

* **this module does not prove that the fine level-three scheme represents the
  full-level-three moduli functor.**  That is a separate, still open theorem;
  see `CURRENT_FRONTIER.md`.
* The `ExistsUnique` results below say that each *individual field-valued*
  curve-with-basis is matched by exactly one *field-valued* parameter point.
  Representability additionally requires the same statement over an arbitrary
  base scheme, functorially in the base — which is not formalized in this
  project.

What *is* available at the scheme level is imported here, from
`RequestProject/Vasiu/StandardModularFineLevelThreeGroupScheme.lean` and
`RequestProject/Vasiu/StandardModularFineLevelThreeFibreSections.lean`:

* `levelBasisMorphism : constantLevelGroupScheme ⟶ threeTorsionScheme`, the
  morphism `(ℤ/3ℤ)²_S ⟶ E[3]` of affine group schemes over the fine level-three
  base induced by the two universal sections, together with the instance
  `levelBasisMorphism_isIso` and the compatibility `levelBasisMorphism_over`
  with the structure morphisms;
* `evalPt_baseChange_universal` and `equivPi_baseChange_universal`, the
  compatibility of the splitting with an arbitrary base change
  `φ : CoordinateRing →+* R'`;
* `levelPairing` with `levelPairing_basis`, `levelPairing_nondegenerate` and
  `zeta_cyclotomic`, identifying the cube root of unity attached to the
  universal basis with `zeta = B/(B+C)`, the root encoded by `B³ = (B+C)³`.

That scheme-level input is *not* yet assembled into a representability
statement; the results below remain field-valued.

The module was previously called `…FineLevelThreeUniversal`, and its header
described the results as "the universal property" and "the moduli
characterization" of the scheme.  Both readings overstate what is proved, and
the name and the wording have been corrected.

## Context

`RequestProject/Vasiu/StandardModularFineLevelThreeScheme.lean` fixes the affine
rational scheme with coordinate ring

`ℚ[B,C]/(B³ - (B+C)³)` localized at `C · a₃ · (a₁³ - 27a₃)`,

the universal Weierstrass equation `Y² + a₁XY + a₃Y = X³` over it, and the two
universal sections `(0,0)` and `(C, B+C)`;
`RequestProject/Vasiu/StandardModularFineLevelThreeTorsion.lean` proves that in
every field-valued fibre those two sections have exact order three and are
independent, and
`RequestProject/Vasiu/StandardModularFineLevelThreeFibreBasis.lean` proves that
they exhaust the fibrewise three-torsion.

## Results

This module proves the field-valued classification of that pair, over an
arbitrary field of characteristic zero, for curves presented in *Deuring normal
form* `Y² + a₁XY + a₃Y = X³` with respect to the first marked point:

* `param_rigidity`: the parameter point is rigid.  If an admissible parameter
  pair `(B, C)` and any admissible pair `(B', C')` are related by an admissible
  linear change of variables which fixes the first section `(0,0)` and carries
  the second section `(C, B+C)` to `(C', B'+C')`, then the change of variables
  is the identity and `(B', C') = (B, C)`.  The proof is the exact
  scaling calculation: the change of variables must be a pure scaling `u`, the
  first coefficient forces `(u - 1)(3Cu + 1) = 0`, and the exceptional branch
  `3Cu = -1` forces `27B² - 9B + 1 = 0` and then `C = -9B²`, at which the
  inverted smoothness factor `a₁³ - 27a₃` vanishes.

* `exists_param_of_deuring`: existence of the normalization.  A Deuring-form
  curve over `K` with `a₃ ≠ 0` and `a₁³ - 27a₃ ≠ 0`, together with a second
  three-torsion point `(x, y)` with `x ≠ 0`, is carried by the explicit scaling

  `u⁻¹ = (3x² - a₁y) / (a₁²y + 6xy + 3a₃x)`

  to the curve and the two sections of an admissible parameter pair.  The two
  polynomial identities that make this work, and the nonvanishing of the
  denominator, are proved by explicit ideal membership certificates modulo the
  curve equation and the three-division cubic.

* `existsUnique_param_of_deuring`: the two statements combined.  Every field
  valued elliptic curve in Deuring form with a full level-three basis
  `((0,0), (x,y))` comes from a **unique** point of the fine-level scheme.

* `exists_deuringCurve_of_addOrderOf_three`: every Weierstrass curve over a
  field with an affine point of exact order three is carried by the explicit
  translation-and-shear `(1, x₀, s, y₀)`, `s` the tangent slope, to a curve in
  Deuring normal form with `a₃ ≠ 0`, taking that point to the origin.

* `existsUnique_param_of_levelThreeBasis`: the field-valued classification for
  an arbitrary presentation.  Every elliptic curve over a field of characteristic
  zero with two affine points of exact order three with distinct
  `X`-coordinates comes from a **unique** point of the fine-level scheme, by a
  change of variables matching the two marked points with the two universal
  sections.  The transport of the affine formulas (`variableChange_equation`,
  `variableChange_negY`, `variableChange_slope`, `variableChange_addX`,
  `variableChange_tangent`) is proved along the way.

* `paramCurve_eq_fibreCurve` and `paramCurve_sections`: the parameter curve and
  its two marked points are exactly the fibre of the universal family and its
  two universal sections at the corresponding point of the scheme, so the
  statements above are statements about the fixed scheme of
  `StandardModularFineLevelThreeScheme`.

Nothing about scheme-valued representability, complex uniformization, Hecke
equivariance or reciprocity is asserted here.
-/

namespace VasiuICM

namespace StandardModularFineLevelThreeScheme

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! ## Coordinate transforms attached to an admissible change of variables -/

section Transforms

variable {K : Type*} [Field K]

/-- The `X`-coordinate of the image of `(x, y)` under the admissible linear
change of variables `V`, i.e. under `(X, Y) ↦ ((X - r)/u², ⋯)`. -/
def variableChangeX (V : VariableChange K) (x : K) : K :=
  ((V.u⁻¹ : Kˣ) : K) ^ 2 * (x - V.r)

/-- The `Y`-coordinate of the image of `(x, y)` under the admissible linear
change of variables `V`, i.e. under `(X, Y) ↦ (⋯, (Y - s(X - r) - t)/u³)`. -/
def variableChangeY (V : VariableChange K) (x y : K) : K :=
  ((V.u⁻¹ : Kˣ) : K) ^ 3 * (y - V.s * (x - V.r) - V.t)

@[simp] theorem variableChangeX_one (x : K) :
    variableChangeX (1 : VariableChange K) x = x := by
  simp [variableChangeX, VariableChange.one_def]

@[simp] theorem variableChangeY_one (x y : K) :
    variableChangeY (1 : VariableChange K) x y = y := by
  simp [variableChangeY, VariableChange.one_def]

theorem variableChangeX_mul (V V' : VariableChange K) (x : K) :
    variableChangeX (V * V') x = variableChangeX V (variableChangeX V' x) := by
  have hu : ((V.u : Kˣ) : K) ≠ 0 := V.u.ne_zero
  have hu' : ((V'.u : Kˣ) : K) ≠ 0 := V'.u.ne_zero
  simp only [variableChangeX, VariableChange.mul_def, mul_inv, Units.val_mul,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem variableChangeY_mul (V V' : VariableChange K) (x y : K) :
    variableChangeY (V * V') x y
      = variableChangeY V (variableChangeX V' x) (variableChangeY V' x y) := by
  have hu : ((V.u : Kˣ) : K) ≠ 0 := V.u.ne_zero
  have hu' : ((V'.u : Kˣ) : K) ≠ 0 := V'.u.ne_zero
  simp only [variableChangeX, variableChangeY, VariableChange.mul_def, mul_inv,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem variableChangeX_inv (V : VariableChange K) (x : K) :
    variableChangeX V⁻¹ (variableChangeX V x) = x := by
  rw [← variableChangeX_mul, inv_mul_cancel, variableChangeX_one]

theorem variableChangeY_inv (V : VariableChange K) (x y : K) :
    variableChangeY V⁻¹ (variableChangeX V x) (variableChangeY V x y) = y := by
  rw [← variableChangeY_mul, inv_mul_cancel, variableChangeY_one]

/-! ### Transport of the affine formulas along a change of variables -/

/-- The negation formula is covariant under an admissible change of variables. -/
theorem variableChange_negY (V : VariableChange K) (W : WeierstrassCurve K)
    (x y : K) :
    (V • W).toAffine.negY (variableChangeX V x) (variableChangeY V x y)
      = variableChangeY V x (W.toAffine.negY x y) := by
  simp only [WeierstrassCurve.Affine.negY, variableChangeX, variableChangeY,
    variableChange_a₁, variableChange_a₃]
  ring

/-- The Weierstrass equation is preserved by an admissible change of
variables. -/
theorem variableChange_equation {V : VariableChange K} {W : WeierstrassCurve K}
    {x y : K} (h : W.toAffine.Equation x y) :
    (V • W).toAffine.Equation (variableChangeX V x) (variableChangeY V x y) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]
  linear_combination (((V.u⁻¹ : Kˣ) : K)) ^ 6 * h

/-- Not being two-torsion is preserved by an admissible change of variables. -/
theorem variableChange_Y_ne {V : VariableChange K} {W : WeierstrassCurve K}
    {x y : K} (hy : y ≠ W.toAffine.negY x y) :
    variableChangeY V x y
      ≠ (V • W).toAffine.negY (variableChangeX V x) (variableChangeY V x y) := by
  have hv : ((V.u⁻¹ : Kˣ) : K) ≠ 0 := (V.u⁻¹).ne_zero
  rw [variableChange_negY]
  intro hcon
  apply hy
  simp only [variableChangeY] at hcon
  have h := mul_left_cancel₀ (pow_ne_zero 3 hv) hcon
  linear_combination h

/-- The tangent slope transforms by `ℓ ↦ (ℓ - s)/u`. -/
theorem variableChange_slope [DecidableEq K] {V : VariableChange K}
    {W : WeierstrassCurve K} {x y : K} (hy : y ≠ W.toAffine.negY x y) :
    (V • W).toAffine.slope (variableChangeX V x) (variableChangeX V x)
        (variableChangeY V x y) (variableChangeY V x y)
      = ((V.u⁻¹ : Kˣ) : K) * (W.toAffine.slope x x y y - V.s) := by
  have hv : ((V.u⁻¹ : Kˣ) : K) ≠ 0 := (V.u⁻¹).ne_zero
  have hT : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (variableChange_Y_ne hy),
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  have hN' : 3 * (variableChangeX V x) ^ 2 + 2 * (V • W).a₂ * (variableChangeX V x)
        + (V • W).a₄ - (V • W).a₁ * (variableChangeY V x y)
      = ((V.u⁻¹ : Kˣ) : K) ^ 4 * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        - V.s * (y - W.toAffine.negY x y)) := by
    simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₂,
      variableChange_a₄, WeierstrassCurve.Affine.negY]
    ring
  have hT' : variableChangeY V x y
        - (V • W).toAffine.negY (variableChangeX V x) (variableChangeY V x y)
      = ((V.u⁻¹ : Kˣ) : K) ^ 3 * (y - W.toAffine.negY x y) := by
    rw [variableChange_negY]
    simp only [variableChangeY]
    ring
  rw [hN', hT']
  field_simp

/-- The third intersection point of a line is covariant under an admissible
change of variables. -/
theorem variableChange_addX (V : VariableChange K) (W : WeierstrassCurve K)
    (x l : K) :
    (V • W).toAffine.addX (variableChangeX V x) (variableChangeX V x)
        (((V.u⁻¹ : Kˣ) : K) * (l - V.s))
      = variableChangeX V (W.toAffine.addX x x l) := by
  simp only [WeierstrassCurve.Affine.addX, variableChangeX, variableChange_a₁,
    variableChange_a₂]
  ring

/-- The tangent-doubling condition is preserved by an admissible change of
variables. -/
theorem variableChange_tangent [DecidableEq K] {V : VariableChange K}
    {W : WeierstrassCurve K} {x y : K} (hy : y ≠ W.toAffine.negY x y)
    (htan : W.toAffine.addX x x (W.toAffine.slope x x y y) = x) :
    (V • W).toAffine.addX (variableChangeX V x) (variableChangeX V x)
        ((V • W).toAffine.slope (variableChangeX V x) (variableChangeX V x)
          (variableChangeY V x y) (variableChangeY V x y))
      = variableChangeX V x := by
  rw [variableChange_slope hy, variableChange_addX, htan]

end Transforms

/-! ## Deuring normal form and admissible parameter pairs -/

section DeuringForm

variable {K : Type*} [Field K]

/-- A Weierstrass curve in *Deuring normal form* `Y² + a₁XY + a₃Y = X³`.  The
affine origin `(0,0)` is a point of order three on it as soon as `a₃ ≠ 0`. -/
def deuringCurve (a1 a3 : K) : WeierstrassCurve K := ⟨a1, 0, a3, 0, 0⟩

@[simp] theorem deuringCurve_a₁ (a1 a3 : K) : (deuringCurve a1 a3).a₁ = a1 := rfl
@[simp] theorem deuringCurve_a₂ (a1 a3 : K) : (deuringCurve a1 a3).a₂ = 0 := rfl
@[simp] theorem deuringCurve_a₃ (a1 a3 : K) : (deuringCurve a1 a3).a₃ = a3 := rfl
@[simp] theorem deuringCurve_a₄ (a1 a3 : K) : (deuringCurve a1 a3).a₄ = 0 := rfl
@[simp] theorem deuringCurve_a₆ (a1 a3 : K) : (deuringCurve a1 a3).a₆ = 0 := rfl

/-- The discriminant of a Deuring-form curve. -/
theorem deuringCurve_Δ (a1 a3 : K) :
    (deuringCurve a1 a3).Δ = a3 ^ 3 * (a1 ^ 3 - 27 * a3) := by
  simp only [deuringCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-! ### Reduction to Deuring normal form -/

/-- An affine point of exact order three is not two-torsion and its tangent line
meets the curve again at the point itself. -/
theorem tangent_of_addOrderOf_three [DecidableEq K] {W : WeierstrassCurve K}
    {x y : K} (hns : W.toAffine.Nonsingular x y)
    (horder : addOrderOf (Point.some hns) = 3) :
    y ≠ W.toAffine.negY x y ∧
      W.toAffine.addX x x (W.toAffine.slope x x y y) = x ∧
      W.toAffine.negAddY x x y (W.toAffine.slope x x y y) = y := by
  have hP3 : (3 : ℕ) • (Point.some hns) = 0 := by
    rw [← horder]; exact addOrderOf_nsmul_eq_zero _
  have hy : y ≠ W.toAffine.negY x y := by
    intro hcon
    have h2 : Point.some hns + Point.some hns = 0 := Point.add_self_of_Y_eq hcon
    have hz : Point.some hns = 0 := by
      have h1 : (3 : ℕ) • (Point.some hns) = Point.some hns := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_nsmul, h2, one_nsmul, zero_add]
      rw [hP3] at h1
      exact h1.symm
    exact Point.some_ne_zero hns hz
  refine ⟨hy, ?_, ?_⟩ <;>
  · have hdouble : Point.some hns + Point.some hns = -Point.some hns := by
      have h1 : (3 : ℕ) • (Point.some hns)
          = Point.some hns + Point.some hns + Point.some hns := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_nsmul, one_nsmul]
      rw [hP3] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    rw [Point.add_self_of_Y_ne' hy] at hdouble
    have heq := neg_injective hdouble
    rw [Point.some.injEq] at heq
    first
      | exact heq.1
      | exact heq.2

/-- The admissible linear change of variables translating an affine point to the
origin and shearing by the tangent slope there. -/
def deuringVariableChange (x0 y0 s : K) : VariableChange K := ⟨1, x0, s, y0⟩

@[simp] theorem deuringVariableChange_x (x0 y0 s x : K) :
    variableChangeX (deuringVariableChange x0 y0 s) x = x - x0 := by
  simp [variableChangeX, deuringVariableChange]

@[simp] theorem deuringVariableChange_y (x0 y0 s x y : K) :
    variableChangeY (deuringVariableChange x0 y0 s) x y = y - s * (x - x0) - y0 := by
  simp [variableChangeY, deuringVariableChange]

/-- **Deuring normal form, coordinate version.**  If `(x₀, y₀)` lies on `W`, if
`s` is its tangent slope, and if the tangent line meets `W` again at `(x₀, y₀)`,
then the translation-and-shear `(1, x₀, s, y₀)` carries `W` to a curve in Deuring
normal form and `(x₀, y₀)` to the origin. -/
theorem deuringVariableChange_smul {W : WeierstrassCurve K} {x0 y0 s : K}
    (heq : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0
      = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆)
    (hs : s * (W.a₃ + W.a₁ * x0 + 2 * y0)
      = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄ - W.a₁ * y0)
    (htan : s ^ 2 + W.a₁ * s - W.a₂ - 3 * x0 = 0) :
    deuringVariableChange x0 y0 s • W
      = deuringCurve (W.a₁ + 2 * s) (W.a₃ + W.a₁ * x0 + 2 * y0) := by
  ext <;>
    simp only [deuringVariableChange, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, deuringCurve,
      inv_one, Units.val_one, one_pow]
  · ring
  · linear_combination -htan
  · ring
  · linear_combination -hs
  · linear_combination -heq

/-- **Deuring normal form.**  A Weierstrass curve over a field with an affine
point of exact order three is carried by an admissible linear change of
variables to a curve `Y² + a₁XY + a₃Y = X³` with `a₃ ≠ 0`, taking that point to
the origin. -/
theorem exists_deuringCurve_of_addOrderOf_three [DecidableEq K]
    {W : WeierstrassCurve K} {x0 y0 : K} (hns : W.toAffine.Nonsingular x0 y0)
    (horder : addOrderOf (Point.some hns) = 3) :
    ∃ (a1 a3 : K) (V : VariableChange K), a3 ≠ 0 ∧ V • W = deuringCurve a1 a3 ∧
      (∀ x : K, variableChangeX V x = x - x0) ∧
      (∀ x y : K, variableChangeY V x y
        = y - W.toAffine.slope x0 x0 y0 y0 * (x - x0) - y0) := by
  obtain ⟨hy, htangent, -⟩ := tangent_of_addOrderOf_three hns horder
  set s : K := W.toAffine.slope x0 x0 y0 y0 with hsdef
  have heq : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0
      = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x0 y0).mp hns.1
  have hT : W.a₃ + W.a₁ * x0 + 2 * y0 ≠ 0 := by
    intro hcon
    apply hy
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hcon
  have hTsub : y0 - W.toAffine.negY x0 y0 = W.a₃ + W.a₁ * x0 + 2 * y0 := by
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have hs : s * (W.a₃ + W.a₁ * x0 + 2 * y0)
      = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄ - W.a₁ * y0 := by
    rw [hsdef, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hTsub]
    exact div_mul_cancel₀ _ hT
  have htan : s ^ 2 + W.a₁ * s - W.a₂ - 3 * x0 = 0 := by
    rw [WeierstrassCurve.Affine.addX] at htangent
    linear_combination htangent
  refine ⟨W.a₁ + 2 * s, W.a₃ + W.a₁ * x0 + 2 * y0, deuringVariableChange x0 y0 s,
    hT, deuringVariableChange_smul heq hs htan, fun x => by simp,
    fun x y => by simp⟩

end DeuringForm

section Universal

variable {K : Type*} [Field K] [CharZero K]

/-- The Weierstrass curve attached to a parameter pair, i.e. the fibre of the
universal fine-level family. -/
def paramCurve (beta gamma : K) : WeierstrassCurve K :=
  deuringCurve (3 * gamma - 1) (paramA3 beta gamma)

/-- An admissible parameter pair: a point of the fine-level scheme with values
in `K`. -/
structure IsAdmissibleParam (beta gamma : K) : Prop where
  /-- the defining relation of the affine level-three quotient -/
  rel : beta ^ 3 = (beta + gamma) ^ 3
  /-- `C` is inverted -/
  gamma_ne : gamma ≠ 0
  /-- `a₃` is inverted -/
  a3_ne : paramA3 beta gamma ≠ 0
  /-- the smoothness factor `a₁³ - 27a₃` is inverted -/
  smooth_ne : paramSmoothFactor beta gamma ≠ 0

/-! ### Identification with the fibre of the universal family -/

section Fibre

variable (beta gamma : K)

@[simp] theorem paramHom_a1 (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    paramHom beta gamma hrel hgamma ha3 hsf a1 = 3 * gamma - 1 := by
  rw [a1_formula]
  simp only [map_sub, map_mul, map_ofNat, map_one, paramHom_c]

@[simp] theorem paramHom_a3 (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    paramHom beta gamma hrel hgamma ha3 hsf a3 = paramA3 beta gamma := by
  rw [a3_formula]
  simp only [paramA3, map_sub, map_mul, map_pow, map_neg, map_ofNat, paramHom_b,
    paramHom_c]

/-- The curve attached to an admissible parameter pair **is** the fibre of the
universal fine-level family at the corresponding point of the scheme. -/
theorem paramCurve_eq_fibreCurve (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    fibreCurve (paramHom beta gamma hrel hgamma ha3 hsf) = paramCurve beta gamma := by
  ext <;> simp [paramCurve, deuringCurve]

/-- The two marked points of the parameter curve are the two universal sections
of the family. -/
theorem paramCurve_sections (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    paramHom beta gamma hrel hgamma ha3 hsf c = gamma ∧
      paramHom beta gamma hrel hgamma ha3 hsf (b + c) = beta + gamma := by
  refine ⟨by simp, ?_⟩
  simp

omit [CharZero K] in
/-- Transport of an affine point of order three along an equality of Weierstrass
curves. -/
theorem exists_nonsingular_addOrderOf_three_of_eq [DecidableEq K]
    {W W' : WeierstrassCurve K} (hWW : W = W') {x y : K}
    {hns : W.toAffine.Nonsingular x y} (h3 : addOrderOf (Point.some hns) = 3) :
    ∃ hns' : W'.toAffine.Nonsingular x y, addOrderOf (Point.some hns') = 3 := by
  subst hWW
  exact ⟨hns, h3⟩

/-- **Non-vacuity.**  On the curve of an admissible parameter pair the second
marked point `(C, B+C)` really is a point of exact order three: this is the
second universal section of the fine-level family, transported along
`paramCurve_eq_fibreCurve`. -/
theorem paramCurve_secondPoint_addOrderOf [DecidableEq K]
    (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0) (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0) :
    ∃ hns : (paramCurve beta gamma).toAffine.Nonsingular gamma (beta + gamma),
      addOrderOf (Point.some hns) = 3 := by
  set phi := paramHom beta gamma hrel hgamma ha3 hsf with hphi
  have hco : phi c = gamma := paramHom_c beta gamma hrel hgamma ha3 hsf
  have hco2 : phi (b + c) = beta + gamma := by
    rw [map_add, hco, paramHom_b beta gamma hrel hgamma ha3 hsf]
  have hns0 : (fibreCurve phi).toAffine.Nonsingular gamma (beta + gamma) := by
    rw [← hco2, ← hco]
    exact secondFibrePoint_nonsingular phi
  have h3 : addOrderOf (Point.some hns0) = 3 := by
    rw [WeierstrassPoint_some_eq_some hns0 (secondFibrePoint_nonsingular phi)
      hco.symm hco2.symm]
    exact secondFibreSection_addOrderOf phi
  exact exists_nonsingular_addOrderOf_three_of_eq
    (paramCurve_eq_fibreCurve beta gamma hrel hgamma ha3 hsf) h3

end Fibre

/-! ### The three-division cubic of a point of order three -/

omit [CharZero K] in
/-- On a Deuring-form curve, an affine point of order three with nonzero
`X`-coordinate satisfies the cubic factor of the three-division polynomial. -/
theorem deuring_cubic_of_tangent [DecidableEq K] {a1 a3 x y : K} (hx : x ≠ 0)
    (heqn : (deuringCurve a1 a3).toAffine.Equation x y)
    (hy : y ≠ (deuringCurve a1 a3).toAffine.negY x y)
    (htangent : (deuringCurve a1 a3).toAffine.addX x x
      ((deuringCurve a1 a3).toAffine.slope x x y y) = x) :
    3 * x ^ 3 + a1 ^ 2 * x ^ 2 + 3 * a1 * a3 * x + 3 * a3 ^ 2 = 0 := by
  have hcurve : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp heqn
    simp only [deuringCurve] at h1
    linear_combination h1
  have hT : y * 2 + x * a1 + a3 ≠ 0 := by
    intro hcon
    apply hy
    simp only [WeierstrassCurve.Affine.negY, deuringCurve]
    linear_combination hcon
  have hslope : (deuringCurve a1 a3).toAffine.slope x x y y
      = (3 * x ^ 2 - a1 * y) / (y * 2 + x * a1 + a3) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [WeierstrassCurve.Affine.negY, deuringCurve]
    ring
  rw [hslope, WeierstrassCurve.Affine.addX] at htangent
  simp only [deuringCurve] at htangent
  set L : K := (3 * x ^ 2 - a1 * y) / (y * 2 + x * a1 + a3) with hLdef
  have hL : L * (y * 2 + x * a1 + a3) = 3 * x ^ 2 - a1 * y := div_mul_cancel₀ _ hT
  have h3 : L ^ 2 + a1 * L = 3 * x := by linear_combination htangent
  have key : (3 * x ^ 2 - a1 * y) ^ 2
      + a1 * (3 * x ^ 2 - a1 * y) * (y * 2 + x * a1 + a3)
      = 3 * x * (y * 2 + x * a1 + a3) ^ 2 := by
    rw [← hL]
    linear_combination (y * 2 + x * a1 + a3) ^ 2 * h3
  have hxP : x * (3 * x ^ 3 + a1 ^ 2 * x ^ 2 + 3 * a1 * a3 * x + 3 * a3 ^ 2) = 0 := by
    linear_combination -key + ((-12 : K) * x + (-1 : K) * a1 ^ 2) * hcurve
  exact (mul_eq_zero.mp hxP).resolve_left hx

omit [CharZero K] in
/-- On a Deuring-form curve, an affine point of exact order three with nonzero
`X`-coordinate satisfies the cubic factor of the three-division polynomial. -/
theorem deuring_cubic_of_order_three [DecidableEq K] {a1 a3 x y : K} (hx : x ≠ 0)
    (hns : (deuringCurve a1 a3).toAffine.Nonsingular x y)
    (horder : addOrderOf (Point.some hns) = 3) :
    3 * x ^ 3 + a1 ^ 2 * x ^ 2 + 3 * a1 * a3 * x + 3 * a3 ^ 2 = 0 :=
  let h := tangent_of_addOrderOf_three hns horder
  deuring_cubic_of_tangent hx hns.1 h.1 h.2.1

/-! ### Existence of the normalization -/

/-- **Existence.**  A Deuring-form curve over a field of characteristic zero,
with invertible `a₃` and invertible smoothness factor `a₁³ - 27a₃`, and with a
second three-torsion point `(x, y)` whose `X`-coordinate is nonzero, is carried
by an admissible linear change of variables to the curve of an admissible
parameter pair, matching the two marked points. -/
theorem exists_param_of_deuring {a1 a3 x y : K}
    (ha3 : a3 ≠ 0) (hsm : a1 ^ 3 - 27 * a3 ≠ 0) (hx : x ≠ 0)
    (hcurve : y ^ 2 + a1 * x * y + a3 * y = x ^ 3)
    (hpsi : 3 * x ^ 3 + a1 ^ 2 * x ^ 2 + 3 * a1 * a3 * x + 3 * a3 ^ 2 = 0) :
    ∃ (beta gamma : K) (V : VariableChange K),
      IsAdmissibleParam beta gamma ∧
        V • deuringCurve a1 a3 = paramCurve beta gamma ∧
        variableChangeX V 0 = 0 ∧ variableChangeY V 0 0 = 0 ∧
        variableChangeX V x = gamma ∧ variableChangeY V x y = beta + gamma := by
  set NN : K := 3 * x ^ 2 - a1 * y with hNdef
  set DD : K := a1 ^ 2 * y + 6 * x * y + 3 * a3 * x with hDdef
  have hE2 : 3 * x * NN ^ 2 - a1 * NN * DD - DD ^ 2 = 0 := by
    rw [hNdef, hDdef]
    linear_combination ((-36 : K) * x ^ 2 + (-3 : K) * x * a1 ^ 2) * hcurve +
      ((-3 : K) * x ^ 2) * hpsi
  have hE1 : 3 * x * y * NN ^ 3 + (y + a3) * NN * DD ^ 2 - x * DD ^ 3 = 0 := by
    rw [hNdef, hDdef]
    linear_combination ((-9 : K) * x ^ 5 * a1 + (-108 : K) * x ^ 4 * y +
        (-6 : K) * x ^ 4 * a1 ^ 3 + (-9 : K) * x ^ 3 * y * a1 ^ 2 +
        (-1 : K) * x ^ 3 * a1 ^ 5 + (-9 : K) * x ^ 3 * a1 ^ 2 * a3 +
        (-36 : K) * x ^ 2 * y ^ 2 * a1 + (-36 : K) * x ^ 2 * y * a1 * a3 +
        (-3 : K) * x ^ 2 * a1 ^ 4 * a3 + (-9 : K) * x ^ 2 * a1 * a3 ^ 2 +
        (-15 : K) * x * y ^ 2 * a1 ^ 3 + (-3 : K) * x * y * a1 ^ 3 * a3 +
        (-3 : K) * x * a1 ^ 3 * a3 ^ 2 + (-1 : K) * y ^ 2 * a1 ^ 5) * hcurve
      + ((-3 : K) * x ^ 5 * a1 + (-9 : K) * x ^ 4 * y + (-1 : K) * x ^ 4 * a1 ^ 3 +
        (3 : K) * x ^ 3 * y * a1 ^ 2 + (1 : K) * x ^ 2 * y * a1 ^ 4 +
        (1 : K) * x * y * a1 ^ 3 * a3) * hpsi
  have hDne : DD ≠ 0 := by
    intro h
    apply mul_ne_zero (pow_ne_zero 4 ha3) hsm
    have key : DD * ((1 : K) * x ^ 2 * y * a1 ^ 3 + (-6 : K) * x ^ 2 * y * a3 +
        ((-1 : K) / 9) * x ^ 2 * a1 ^ 6 + ((7 : K) / 3) * x ^ 2 * a1 ^ 3 * a3 +
        (-3 : K) * x ^ 2 * a3 ^ 2 + ((2 : K) / 9) * x * y * a1 ^ 5 +
        (-1 : K) * x * y * a1 ^ 2 * a3 + ((-1 : K) / 27) * x * a1 ^ 8 +
        (1 : K) * x * a1 ^ 5 * a3 + (-5 : K) * x * a1 ^ 2 * a3 ^ 2 +
        ((-1 : K) / 27) * y * a1 ^ 7 + ((5 : K) / 3) * y * a1 ^ 4 * a3 +
        (-10 : K) * y * a1 * a3 ^ 2 + ((-1 : K) / 27) * a1 ^ 7 * a3 +
        ((2 : K) / 3) * a1 ^ 4 * a3 ^ 2 + (1 : K) * a1 * a3 ^ 3)
        = a3 ^ 4 * (a1 ^ 3 - 27 * a3) := by
      rw [hDdef]
      linear_combination ((6 : K) * x ^ 3 * a1 ^ 3 + (-36 : K) * x ^ 3 * a3 +
          ((7 : K) / 3) * x ^ 2 * a1 ^ 5 + (-12 : K) * x ^ 2 * a1 ^ 2 * a3 +
          (9 : K) * x * a1 ^ 4 * a3 + (-60 : K) * x * a1 * a3 ^ 2 +
          ((-1 : K) / 27) * a1 ^ 9 + ((5 : K) / 3) * a1 ^ 6 * a3 +
          (-10 : K) * a1 ^ 3 * a3 ^ 2) * hcurve
        + ((2 : K) * x ^ 3 * a1 ^ 3 + (-12 : K) * x ^ 3 * a3 +
          ((1 : K) / 9) * x ^ 2 * a1 ^ 5 + (-2 : K) * x * y * a1 ^ 4 +
          (12 : K) * x * y * a1 * a3 + ((-1 : K) / 27) * x * a1 ^ 7 +
          (1 : K) * x * a1 ^ 4 * a3 + (-8 : K) * x * a1 * a3 ^ 2 +
          ((-1 : K) / 3) * y * a1 ^ 6 + ((11 : K) / 3) * y * a1 ^ 3 * a3 +
          ((-1 : K) / 3) * a1 ^ 3 * a3 ^ 2 + (9 : K) * a3 ^ 3) * hpsi
    rw [← key, h, zero_mul]
  have hNne : NN ≠ 0 := by
    intro h
    apply hDne
    have hsq : DD ^ 2 = 0 := by rw [h] at hE2; linear_combination -hE2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  set v : K := NN / DD with hvdef
  have hv0 : v ≠ 0 := div_ne_zero hNne hDne
  have hv2eq : 3 * x * v ^ 2 - a1 * v - 1 = 0 := by
    rw [hvdef]
    field_simp
    linear_combination hE2
  have hv3eq : 3 * x * y * v ^ 3 + (y + a3) * v - x = 0 := by
    rw [hvdef]
    field_simp
    linear_combination hE1
  set V : VariableChange K := ⟨(Units.mk0 v hv0)⁻¹, 0, 0, 0⟩ with hVdef
  have hu : (((V.u⁻¹ : Kˣ)) : K) = v := by simp [hVdef]
  have hr : V.r = 0 := rfl
  have hs : V.s = 0 := rfl
  have ht : V.t = 0 := rfl
  have hgamne : v ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv0) hx
  have hgam1 : 3 * (v ^ 2 * x) - 1 = v * a1 := by linear_combination hv2eq
  have hA3 : paramA3 (v ^ 3 * y - v ^ 2 * x) (v ^ 2 * x) = v ^ 3 * a3 := by
    simp only [paramA3]
    linear_combination (-v ^ 2) * hv3eq
  have hA3ne : paramA3 (v ^ 3 * y - v ^ 2 * x) (v ^ 2 * x) ≠ 0 := by
    rw [hA3]; exact mul_ne_zero (pow_ne_zero 3 hv0) ha3
  have hsfeq : paramSmoothFactor (v ^ 3 * y - v ^ 2 * x) (v ^ 2 * x)
      = v ^ 3 * (a1 ^ 3 - 27 * a3) := by
    simp only [paramSmoothFactor]
    rw [hA3]
    linear_combination ((3 * (v ^ 2 * x) - 1) ^ 2 + (3 * (v ^ 2 * x) - 1) * (v * a1)
      + (v * a1) ^ 2) * hgam1
  have hpt : (v ^ 3 * y) ^ 2 + (v * a1) * (v ^ 2 * x) * (v ^ 3 * y)
      + (v ^ 3 * a3) * (v ^ 3 * y) = (v ^ 2 * x) ^ 3 := by
    linear_combination v ^ 6 * hcurve
  have hA3' : -3 * (v ^ 2 * x) ^ 2 - (v ^ 3 * y - v ^ 2 * x)
      - 3 * (v ^ 3 * y - v ^ 2 * x) * (v ^ 2 * x) = v ^ 3 * a3 := by
    simpa only [paramA3] using hA3
  have hquad : 3 * (v ^ 3 * y - v ^ 2 * x) ^ 2
      + 3 * (v ^ 3 * y - v ^ 2 * x) * (v ^ 2 * x) + (v ^ 2 * x) ^ 2 = 0 := by
    have h : (v ^ 2 * x) * (3 * (v ^ 3 * y - v ^ 2 * x) ^ 2
        + 3 * (v ^ 3 * y - v ^ 2 * x) * (v ^ 2 * x) + (v ^ 2 * x) ^ 2) = 0 := by
      linear_combination -hpt - (v ^ 2 * x) * (v ^ 3 * y) * hgam1 - (v ^ 3 * y) * hA3'
    exact (mul_eq_zero.mp h).resolve_left hgamne
  refine ⟨v ^ 3 * y - v ^ 2 * x, v ^ 2 * x, V,
    ⟨by linear_combination (-(v ^ 2 * x)) * hquad, hgamne, hA3ne, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsfeq]; exact mul_ne_zero (pow_ne_zero 3 hv0) hsm
  · ext <;>
      simp only [paramCurve, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, deuringCurve, paramA3, hu, hr, hs, ht]
    · linear_combination -hv2eq
    · ring
    · linear_combination v ^ 2 * hv3eq
    · ring
    · ring
  · simp [variableChangeX, hr]
  · simp [variableChangeY, hr, hs, ht]
  · simp [variableChangeX, hr, hu]
  · simp only [variableChangeY, hr, hs, ht, hu]
    ring

/-! ### Rigidity of the parameter point -/

/-- **Rigidity.**  An admissible linear change of variables between the curves
of two admissible parameter pairs which fixes the first marked point `(0,0)` and
matches the second marked points is the identity, and the two parameter pairs
coincide. -/
theorem param_rigidity {beta gamma beta' gamma' : K}
    (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0)
    (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0)
    (V : VariableChange K)
    (hcurve : V • paramCurve beta gamma = paramCurve beta' gamma')
    (hfirstX : variableChangeX V 0 = 0) (hfirstY : variableChangeY V 0 0 = 0)
    (hsecondX : variableChangeX V gamma = gamma')
    (hsecondY : variableChangeY V gamma (beta + gamma) = beta' + gamma') :
    V = 1 ∧ beta' = beta ∧ gamma' = gamma := by
  set v : K := ((V.u⁻¹ : Kˣ) : K) with hvdef
  have hv0 : v ≠ 0 := (V.u⁻¹).ne_zero
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv0
  have hA : 3 * beta ^ 2 + 3 * beta * gamma + gamma ^ 2 = 0 := by
    have h : gamma * (3 * beta ^ 2 + 3 * beta * gamma + gamma ^ 2) = 0 := by
      linear_combination -hrel
    exact (mul_eq_zero.mp h).resolve_left hgamma
  have hr : V.r = 0 := by
    simp only [variableChangeX, zero_sub, mul_eq_zero, neg_eq_zero] at hfirstX
    rcases hfirstX with h | h
    · exact absurd h (pow_ne_zero 2 hv0)
    · exact h
  have ht : V.t = 0 := by
    simp only [variableChangeY, hr, zero_sub, sub_self, mul_zero, mul_eq_zero,
      neg_eq_zero] at hfirstY
    rcases hfirstY with h | h
    · exact absurd h hv3
    · exact h
  have h1 := congrArg WeierstrassCurve.a₁ hcurve
  have h3 := congrArg WeierstrassCurve.a₃ hcurve
  have h4 := congrArg WeierstrassCurve.a₄ hcurve
  simp only [paramCurve, deuringCurve, variableChange_a₁, variableChange_a₃,
    variableChange_a₄, hr, ht, ← hvdef] at h1 h3 h4
  simp only [variableChangeX, variableChangeY, hr, ht, ← hvdef] at hsecondX hsecondY
  have hs : V.s = 0 := by
    have h : v ^ 4 * (V.s * paramA3 beta gamma) = 0 := by linear_combination -h4
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero 4 hv0)
    · exact (mul_eq_zero.mp h).resolve_right ha3
  rw [hs] at h1 hsecondY
  have hgamma' : gamma' = v ^ 2 * gamma := by linear_combination -hsecondX
  have hbeta' : beta' = v ^ 3 * (beta + gamma) - v ^ 2 * gamma := by
    linear_combination -hsecondY - hgamma'
  subst hgamma' hbeta'
  by_cases hv1 : v = 1
  · refine ⟨?_, by rw [hv1]; ring, by rw [hv1]; ring⟩
    have hu1 : (V.u⁻¹ : Kˣ) = 1 := Units.val_eq_one.mp hv1
    have hu : V.u = 1 := inv_eq_one.mp hu1
    ext <;> simp [VariableChange.one_def, hu, hr, hs, ht]
  · exfalso
    have hfac : (v - 1) * (3 * gamma * v + 1) = 0 := by linear_combination -h1
    have hv : 3 * gamma * v + 1 = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hv1
      · exact h
    have hkey : gamma * (v ^ 3 * ((v - 1) * (1 - 3 * beta * (v + 1)))) = 0 := by
      simp only [paramA3] at h3
      linear_combination (-1 : K) * h3 + gamma * (v ^ 4 - v ^ 2) * hv
    have hlin : 1 - 3 * beta * (v + 1) = 0 := by
      rcases mul_eq_zero.mp hkey with h | h
      · exact absurd h hgamma
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hv3
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h) hv1
      · exact h
    have hbg : gamma * (3 * beta - 1) = beta := by
      linear_combination (-gamma) * hlin + (-beta) * hv
    have hbeta0 : beta ≠ 0 := by
      intro h
      rw [h] at hbg
      exact hgamma (by linear_combination -hbg)
    have hQ : 27 * beta ^ 2 - 9 * beta + 1 = 0 := by
      have h : beta ^ 2 * (27 * beta ^ 2 - 9 * beta + 1) = 0 := by
        linear_combination (3 * beta - 1) ^ 2 * hA
          - (3 * beta * (3 * beta - 1) + gamma * (3 * beta - 1) + beta) * hbg
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hbeta0)
    have h3b : 3 * beta - 1 ≠ 0 := by
      intro h
      exact one_ne_zero (α := K) (by linear_combination hQ - 9 * beta * h)
    have hgam : gamma = -9 * beta ^ 2 := by
      have h : gamma * (3 * beta - 1) = (-9 * beta ^ 2) * (3 * beta - 1) := by
        linear_combination hbg + beta * hQ
      exact mul_right_cancel₀ h3b h
    apply hsf
    rw [hgam]
    simp only [paramSmoothFactor, paramA3]
    linear_combination (-729 * beta ^ 4 - 243 * beta ^ 3 + 108 * beta ^ 2
      + 18 * beta - 1) * hQ

/-! ### The field-valued classification -/

/-- **Uniqueness of the parameter point.**  If two admissible linear changes of
variables carry the same marked curve `(W, (x₀,y₀), (x₁,y₁))` to the curves and
sections of two parameter pairs, and the first pair is admissible, then the two
parameter pairs coincide. -/
theorem param_eq_of_variableChange {W : WeierstrassCurve K} {x0 y0 x1 y1 : K}
    {beta gamma beta' gamma' : K} (h : IsAdmissibleParam beta gamma)
    {V V' : VariableChange K}
    (hV : V • W = paramCurve beta gamma)
    (hV0x : variableChangeX V x0 = 0) (hV0y : variableChangeY V x0 y0 = 0)
    (hV1x : variableChangeX V x1 = gamma)
    (hV1y : variableChangeY V x1 y1 = beta + gamma)
    (hV' : V' • W = paramCurve beta' gamma')
    (hV'0x : variableChangeX V' x0 = 0) (hV'0y : variableChangeY V' x0 y0 = 0)
    (hV'1x : variableChangeX V' x1 = gamma')
    (hV'1y : variableChangeY V' x1 y1 = beta' + gamma') :
    beta' = beta ∧ gamma' = gamma := by
  have hcomp : (V' * V⁻¹) • paramCurve beta gamma = paramCurve beta' gamma' := by
    rw [← hV, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    exact hV'
  have hX : ∀ t : K, variableChangeX (V' * V⁻¹) (variableChangeX V t)
      = variableChangeX V' t := by
    intro t
    rw [variableChangeX_mul, variableChangeX_inv]
  have hY : ∀ t s : K, variableChangeY (V' * V⁻¹) (variableChangeX V t)
      (variableChangeY V t s) = variableChangeY V' t s := by
    intro t s
    rw [variableChangeY_mul, variableChangeX_inv, variableChangeY_inv]
  have hfirstX : variableChangeX (V' * V⁻¹) 0 = 0 := by
    have h0 := hX x0
    rw [hV0x] at h0
    rw [h0, hV'0x]
  have hfirstY : variableChangeY (V' * V⁻¹) 0 0 = 0 := by
    have h0 := hY x0 y0
    rw [hV0x, hV0y] at h0
    rw [h0, hV'0y]
  have hsecondX : variableChangeX (V' * V⁻¹) gamma = gamma' := by
    have h0 := hX x1
    rw [hV1x] at h0
    rw [h0, hV'1x]
  have hsecondY : variableChangeY (V' * V⁻¹) gamma (beta + gamma)
      = beta' + gamma' := by
    have h0 := hY x1 y1
    rw [hV1x, hV1y] at h0
    rw [h0, hV'1y]
  obtain ⟨-, hb, hg⟩ := param_rigidity h.rel h.gamma_ne h.a3_ne h.smooth_ne
    (V' * V⁻¹) hcomp hfirstX hfirstY hsecondX hsecondY
  exact ⟨hb, hg⟩

/-- **The universal property of the fine level-three scheme, in Deuring form.**
Let `E : Y² + a₁XY + a₃Y = X³` be an elliptic curve over a field of
characteristic zero (`a₃` and `a₁³ - 27a₃` invertible), so that `(0,0)` is a
point of order three on it, and let `(x, y)` be a point of order three of `E`
which is not a multiple of `(0,0)`, i.e. has `x ≠ 0`.  Then there is a **unique**
point `(B, C)` of the fine level-three scheme, and an admissible linear change
of variables carrying `E` to the fibre of the universal family at `(B, C)`, the
point `(0,0)` to the first universal section and `(x, y)` to the second
universal section. -/
theorem existsUnique_param_of_deuring [DecidableEq K] {a1 a3 x y : K}
    (ha3 : a3 ≠ 0) (hsm : a1 ^ 3 - 27 * a3 ≠ 0) (hx : x ≠ 0)
    (hns : (deuringCurve a1 a3).toAffine.Nonsingular x y)
    (horder : addOrderOf (Point.some hns) = 3) :
    ∃! p : K × K, IsAdmissibleParam p.1 p.2 ∧
      ∃ V : VariableChange K, V • deuringCurve a1 a3 = paramCurve p.1 p.2 ∧
        variableChangeX V 0 = 0 ∧ variableChangeY V 0 0 = 0 ∧
        variableChangeX V x = p.2 ∧ variableChangeY V x y = p.1 + p.2 := by
  have hcurve : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    simp only [deuringCurve] at h1
    linear_combination h1
  have hpsi := deuring_cubic_of_order_three hx hns horder
  obtain ⟨beta, gamma, V, hadm, hVcurve, hV1, hV2, hV3, hV4⟩ :=
    exists_param_of_deuring ha3 hsm hx hcurve hpsi
  refine ⟨(beta, gamma), ⟨hadm, V, hVcurve, hV1, hV2, hV3, hV4⟩, ?_⟩
  rintro ⟨beta', gamma'⟩ ⟨-, V', hV'curve, hV'1, hV'2, hV'3, hV'4⟩
  obtain ⟨hb, hg⟩ := param_eq_of_variableChange hadm hVcurve hV1 hV2 hV3 hV4
    hV'curve hV'1 hV'2 hV'3 hV'4
  exact Prod.ext hb hg

/-- **The universal property of the fine level-three scheme.**  Let `W` be an
elliptic curve over a field of characteristic zero (nonzero discriminant) and let
`(x₀, y₀)` and `(x₁, y₁)` be two affine points of exact order three with distinct
`X`-coordinates, i.e. a full level-three basis.  Then there is a **unique** point
`(B, C)` of the fine level-three scheme, together with an admissible linear
change of variables carrying `W` to the fibre of the universal family at
`(B, C)`, the first point to the first universal section and the second point to
the second universal section. -/
theorem existsUnique_param_of_levelThreeBasis [DecidableEq K]
    {W : WeierstrassCurve K} {x0 y0 x1 y1 : K} (hd : W.Δ ≠ 0)
    (hP : W.toAffine.Nonsingular x0 y0) (hPorder : addOrderOf (Point.some hP) = 3)
    (hQ : W.toAffine.Nonsingular x1 y1) (hQorder : addOrderOf (Point.some hQ) = 3)
    (hne : x1 ≠ x0) :
    ∃! p : K × K, IsAdmissibleParam p.1 p.2 ∧
      ∃ V : VariableChange K, V • W = paramCurve p.1 p.2 ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = p.2 ∧ variableChangeY V x1 y1 = p.1 + p.2 := by
  obtain ⟨a1, a3, V0, ha3, hV0, hV0x, hV0y⟩ :=
    exists_deuringCurve_of_addOrderOf_three hP hPorder
  -- the second point in the Deuring model
  set x' : K := variableChangeX V0 x1 with hx'def
  set y' : K := variableChangeY V0 x1 y1 with hy'def
  have hx0 : variableChangeX V0 x0 = 0 := by rw [hV0x]; ring
  have hy00 : variableChangeY V0 x0 y0 = 0 := by rw [hV0y]; ring
  have hx'ne : x' ≠ 0 := by
    rw [hx'def, hV0x]
    exact sub_ne_zero.mpr hne
  -- the discriminant of the Deuring model is nonzero
  have hdelta : a3 ^ 3 * (a1 ^ 3 - 27 * a3) ≠ 0 := by
    rw [← deuringCurve_Δ, ← hV0, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (V0.u⁻¹).ne_zero) hd
  have hsm : a1 ^ 3 - 27 * a3 ≠ 0 := fun h => hdelta (by rw [h, mul_zero])
  -- the second point satisfies the equation and the three-division cubic
  have heqn : (deuringCurve a1 a3).toAffine.Equation x' y' := by
    rw [← hV0]
    exact variableChange_equation hQ.1
  have hcurve : y' ^ 2 + a1 * x' * y' + a3 * y' = x' ^ 3 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x' y').mp heqn
    simp only [deuringCurve] at h1
    linear_combination h1
  obtain ⟨hyQ, htanQ, -⟩ := tangent_of_addOrderOf_three hQ hQorder
  have hy' : y' ≠ (deuringCurve a1 a3).toAffine.negY x' y' := by
    rw [← hV0]
    exact variableChange_Y_ne hyQ
  have htan' : (deuringCurve a1 a3).toAffine.addX x' x'
      ((deuringCurve a1 a3).toAffine.slope x' x' y' y') = x' := by
    rw [← hV0]
    exact variableChange_tangent hyQ htanQ
  have hpsi := deuring_cubic_of_tangent hx'ne heqn hy' htan'
  -- normalize the Deuring model
  obtain ⟨beta, gamma, V1, hadm, hV1curve, hV11, hV12, hV13, hV14⟩ :=
    exists_param_of_deuring ha3 hsm hx'ne hcurve hpsi
  have hmul : (V1 * V0) • W = paramCurve beta gamma := by
    rw [mul_smul, hV0]
    exact hV1curve
  refine ⟨(beta, gamma), ⟨hadm, V1 * V0, hmul, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [variableChangeX_mul, hx0, hV11]
  · rw [variableChangeY_mul, hx0, hy00, hV12]
  · rw [variableChangeX_mul, ← hx'def, hV13]
  · rw [variableChangeY_mul, ← hx'def, ← hy'def, hV14]
  · rintro ⟨beta', gamma'⟩ ⟨-, V', hV'curve, hV'1, hV'2, hV'3, hV'4⟩
    obtain ⟨hb, hg⟩ := param_eq_of_variableChange hadm hmul
      (by rw [variableChangeX_mul, hx0, hV11])
      (by rw [variableChangeY_mul, hx0, hy00, hV12])
      (by rw [variableChangeX_mul, ← hx'def, hV13])
      (by rw [variableChangeY_mul, ← hx'def, ← hy'def, hV14])
      hV'curve hV'1 hV'2 hV'3 hV'4
    exact Prod.ext hb hg

omit [CharZero K] in
/-- An admissible parameter pair is its own normalization: the identity change
of variables realizes it.  Together with the uniqueness part of
`existsUnique_param_of_deuring` this says that the point of the fine-level
scheme attached to the curve and sections of `(B, C)` is `(B, C)` itself. -/
theorem param_isNormalized {beta gamma : K} (h : IsAdmissibleParam beta gamma) :
    IsAdmissibleParam beta gamma ∧ ∃ V : VariableChange K,
      V • deuringCurve (3 * gamma - 1) (paramA3 beta gamma) = paramCurve beta gamma ∧
        variableChangeX V 0 = 0 ∧ variableChangeY V 0 0 = 0 ∧
        variableChangeX V gamma = gamma ∧
        variableChangeY V gamma (beta + gamma) = beta + gamma :=
  ⟨h, 1, one_smul _ _, by simp, by simp, by simp, by simp⟩

end Universal

end

end StandardModularFineLevelThreeScheme

end VasiuICM
