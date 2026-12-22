import Mathlib
import RequestProject.Foundations.TripleFormulaChecks

/-!
# Multiplication by three on `y² + a₁xy + a₃y = x³`

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Over a field, for a nonsingular point with
scaled coordinates `(X/λ², Y/λ³)` (`A₁ = λa₁`, `A₃ = λ³a₃`), `D = 2Y + A₁X + A₃ ≠ 0` and
`ψ₃(X) ≠ 0` (computed with `A₁`, `A₃`):

`3 • (X/λ², Y/λ³) = (N(X)/(λ² ψ₃(X)²), Ω(X, Y)/(λ³ ψ₃(X)³))`   (`three_nsmul_scaled`).

The polynomial identities are the kernel-checked `TripleFormula.G1`–`G3`; this module is the
chord–tangent glue.
-/

set_option linter.unusedSectionVars false

namespace VasiuICM
namespace TripleFormula

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F]

/-- The curve `y² + a₁xy + a₃y = x³`. -/
def W (a1 a3 : F) : WeierstrassCurve F := ⟨a1, 0, a3, 0, 0⟩

variable (a1 a3 lam : F)

@[simp] theorem W_a₁ : (W a1 a3).a₁ = a1 := rfl
@[simp] theorem W_a₂ : (W a1 a3).a₂ = 0 := rfl
@[simp] theorem W_a₃ : (W a1 a3).a₃ = a3 := rfl
@[simp] theorem W_a₄ : (W a1 a3).a₄ = 0 := rfl
@[simp] theorem W_a₆ : (W a1 a3).a₆ = 0 := rfl

theorem some_eq_some' {x₁ y₁ x₂ y₂ : F} (h₁ : (W a1 a3).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W a1 a3).toAffine.Nonsingular x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.some _ _ h₁ = Point.some _ _ h₂ := by
  subst hx; subst hy; rfl

variable {lam}

theorem equation_scaled_iff (hl : lam ≠ 0) (X Y : F) :
    (W a1 a3).toAffine.Equation (X / lam ^ 2) (Y / lam ^ 3) ↔
      Y ^ 2 + (lam * a1) * X * Y + (lam ^ 3 * a3) * Y = X ^ 3 := by
  rw [equation_iff]
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆]
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; field_simp; linear_combination h

theorem negY_scaled' (hl : lam ≠ 0) (X Y : F) :
    (W a1 a3).toAffine.negY (X / lam ^ 2) (Y / lam ^ 3) =
      (-Y - lam * a1 * X - lam ^ 3 * a3) / lam ^ 3 := by
  simp only [negY, W_a₁, W_a₃]
  field_simp

theorem addX_scaled' (hl : lam ≠ 0) (X₁ X₂ M K : F) (hK : K ≠ 0) :
    (W a1 a3).toAffine.addX (X₁ / lam ^ 2) (X₂ / lam ^ 2) (M / (lam * K)) =
      (M ^ 2 + lam * a1 * M * K - (X₁ + X₂) * K ^ 2) / (lam ^ 2 * K ^ 2) := by
  simp only [addX, W_a₁, W_a₂]
  field_simp
  ring

theorem negAddY_scaled' (hl : lam ≠ 0) (X₁ X₂ Y₁ M K X₃ : F) (hK : K ≠ 0)
    (hX : (W a1 a3).toAffine.addX (X₁ / lam ^ 2) (X₂ / lam ^ 2) (M / (lam * K)) =
      X₃ / lam ^ 2) :
    (W a1 a3).toAffine.negAddY (X₁ / lam ^ 2) (X₂ / lam ^ 2) (Y₁ / lam ^ 3)
        (M / (lam * K)) = (M * (X₃ - X₁) + Y₁ * K) / (lam ^ 3 * K) := by
  rw [negAddY, hX]
  field_simp

/-- Chord glue (generic `λ`). -/
theorem add_chord' (hl : lam ≠ 0) {X₁ Y₁ X₂ Y₂ M K X₃ Y₃ : F}
    (h₁ : (W a1 a3).toAffine.Nonsingular (X₁ / lam ^ 2) (Y₁ / lam ^ 3))
    (h₂ : (W a1 a3).toAffine.Nonsingular (X₂ / lam ^ 2) (Y₂ / lam ^ 3))
    (hX12 : X₁ - X₂ ≠ 0) (hK : K ≠ 0)
    (hM : M * (X₁ - X₂) = (Y₁ - Y₂) * K)
    (hX : M ^ 2 + lam * a1 * M * K - (X₁ + X₂) * K ^ 2 = X₃ * K ^ 2)
    (hY : M * (X₃ - X₁) + Y₁ * K = Y₃ * K) :
    ∃ h₃ : (W a1 a3).toAffine.Nonsingular (X₃ / lam ^ 2)
        ((W a1 a3).toAffine.negY (X₃ / lam ^ 2) (Y₃ / lam ^ 3)),
      Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  have hx : X₁ / lam ^ 2 ≠ X₂ / lam ^ 2 := by
    intro h; apply hX12; field_simp at h; linear_combination h
  have hslope : (W a1 a3).toAffine.slope (X₁ / lam ^ 2) (X₂ / lam ^ 2) (Y₁ / lam ^ 3)
      (Y₂ / lam ^ 3) = M / (lam * K) := by
    rw [slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx) (mul_ne_zero hl hK)]
    field_simp
    linear_combination (-1 : F) * hM
  have hAX : (W a1 a3).toAffine.addX (X₁ / lam ^ 2) (X₂ / lam ^ 2) (M / (lam * K)) =
      X₃ / lam ^ 2 := by
    rw [addX_scaled' _ _ hl _ _ _ _ hK, hX]
    field_simp
  have hYY : (M * (X₃ - X₁) + Y₁ * K) / (lam ^ 3 * K) = Y₃ / lam ^ 3 := by
    rw [hY]; field_simp
  rw [Point.add_of_X_ne hx]
  refine ⟨?_, some_eq_some' _ _ _ _ ?_ ?_⟩
  · have := nonsingular_add h₁ h₂ (fun hxy => hx hxy.left)
    rw [addY, hslope, hAX, negAddY_scaled' _ _ hl _ _ _ _ _ _ hK hAX] at this
    convert this using 2
    exact hYY.symm
  · rw [hslope, hAX]
  · rw [addY, hslope, hAX, negAddY_scaled' _ _ hl _ _ _ _ _ _ hK hAX, hYY]

/-- Tangent glue (generic `λ`). -/
theorem add_tangent' (hl : lam ≠ 0) {X Y M K X₃ Y₃ : F}
    (h₁ : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3))
    (hD : 2 * Y + lam * a1 * X + lam ^ 3 * a3 ≠ 0) (hK : K ≠ 0)
    (hM : M * (2 * Y + lam * a1 * X + lam ^ 3 * a3) = (3 * (X * X) - lam * a1 * Y) * K)
    (hX : M ^ 2 + lam * a1 * M * K - 2 * X * K ^ 2 = X₃ * K ^ 2)
    (hY : M * (X₃ - X) + Y * K = Y₃ * K) :
    ∃ h₃ : (W a1 a3).toAffine.Nonsingular (X₃ / lam ^ 2)
        ((W a1 a3).toAffine.negY (X₃ / lam ^ 2) (Y₃ / lam ^ 3)),
      Point.some _ _ h₁ + Point.some _ _ h₁ = Point.some _ _ h₃ := by
  have hden : Y / lam ^ 3 - (W a1 a3).toAffine.negY (X / lam ^ 2) (Y / lam ^ 3) =
      (2 * Y + lam * a1 * X + lam ^ 3 * a3) / lam ^ 3 := by
    rw [negY_scaled' _ _ hl]; field_simp; ring
  have hy : Y / lam ^ 3 ≠ (W a1 a3).toAffine.negY (X / lam ^ 2) (Y / lam ^ 3) := by
    intro h; apply hD
    have h0 := hden; rw [← h, sub_self] at h0
    field_simp at h0; linear_combination -h0
  have hslope : (W a1 a3).toAffine.slope (X / lam ^ 2) (X / lam ^ 2) (Y / lam ^ 3)
      (Y / lam ^ 3) = M / (lam * K) := by
    rw [slope_of_Y_ne rfl hy, hden]
    simp only [W_a₁, W_a₂, W_a₄]
    rw [div_eq_div_iff (div_ne_zero hD (pow_ne_zero 3 hl)) (mul_ne_zero hl hK)]
    field_simp
    linear_combination (-1 : F) * hM
  have hAX : (W a1 a3).toAffine.addX (X / lam ^ 2) (X / lam ^ 2) (M / (lam * K)) =
      X₃ / lam ^ 2 := by
    rw [addX_scaled' _ _ hl _ _ _ _ hK, show (X + X) = 2 * X by ring, hX]
    field_simp
  have hYY : (M * (X₃ - X) + Y * K) / (lam ^ 3 * K) = Y₃ / lam ^ 3 := by
    rw [hY]; field_simp
  rw [Point.add_self_of_Y_ne hy]
  refine ⟨?_, some_eq_some' _ _ _ _ ?_ ?_⟩
  · have := nonsingular_add h₁ h₁ (fun hxy => hy hxy.right)
    rw [addY, hslope, hAX, negAddY_scaled' _ _ hl _ _ _ _ _ _ hK hAX] at this
    convert this using 2
    exact hYY.symm
  · rw [hslope, hAX]
  · rw [addY, hslope, hAX, negAddY_scaled' _ _ hl _ _ _ _ _ _ hK hAX, hYY]

theorem three_nsmul_point {P : (W a1 a3).toAffine.Point} : 3 • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

/-- Chord–tangent core of the tripling formula, in terms of abstract quantities satisfying the
three identities `G1`–`G3`. -/
theorem three_nsmul_core (hl : lam ≠ 0) {X Y d M1 X2 Y2 Mn ψ N Ω : F}
    (h : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3))
    (hd : d = 2 * Y + lam * a1 * X + lam ^ 3 * a3) (hd0 : d ≠ 0) (hψ : ψ ≠ 0)
    (hM1 : M1 = 3 * X * X - lam * a1 * Y)
    (hX2 : X2 = M1 * M1 + lam * a1 * M1 * d - 2 * X * d * d)
    (hY2 : Y2 = M1 * ψ - Y * d * d * d - lam * a1 * X2 * d - lam ^ 3 * a3 * d * d * d)
    (hMn : Mn = -(Y2 - Y * d * d * d))
    (g1 : X2 - X * d * d + ψ = 0)
    (g2 : Mn * Mn + lam * a1 * Mn * d * ψ - (X2 + X * d * d) * ψ * ψ - N * d * d = 0)
    (g3 : Mn * (N * d * d - X2 * ψ * ψ) + Y2 * ψ ^ 3 + lam * a1 * N * d ^ 3 * ψ +
      lam ^ 3 * a3 * d ^ 3 * ψ ^ 3 + Ω * d ^ 3 = 0) :
    ∃ h₃ : (W a1 a3).toAffine.Nonsingular (N / ψ ^ 2 / lam ^ 2) (Ω / ψ ^ 3 / lam ^ 3),
      3 • Point.some _ _ h = Point.some _ _ h₃ := by
  -- doubling
  obtain ⟨h₂, e₂⟩ := add_tangent' a1 a3 hl h (hd ▸ hd0) hd0 (M := M1)
    (X₃ := X2 / d ^ 2) (Y₃ := (Y * d ^ 3 - M1 * ψ) / d ^ 3)
    (by rw [hd, hM1]; ring) (by field_simp; linear_combination (-1 : F) * hX2)
    (by field_simp; linear_combination M1 * g1)
  have en : (W a1 a3).toAffine.negY (X2 / d ^ 2 / lam ^ 2)
      ((Y * d ^ 3 - M1 * ψ) / d ^ 3 / lam ^ 3) = Y2 / d ^ 3 / lam ^ 3 := by
    rw [negY_scaled' _ _ hl, hY2]; field_simp; ring
  have h₂' : (W a1 a3).toAffine.Nonsingular (X2 / d ^ 2 / lam ^ 2) (Y2 / d ^ 3 / lam ^ 3) :=
    en ▸ h₂
  have e₂' : Point.some _ _ h + Point.some _ _ h = Point.some _ _ h₂' := e₂.trans (some_eq_some' _ _ _ _ rfl en)
  -- chord
  obtain ⟨h₃, e₃⟩ := add_chord' a1 a3 hl h₂' h (M := Mn) (K := d * ψ)
    (X₃ := N / ψ ^ 2) (Y₃ := -(lam * a1) * N / ψ ^ 2 - lam ^ 3 * a3 - Ω / ψ ^ 3)
    (by
      rw [show X2 / d ^ 2 - X = -ψ / d ^ 2 by field_simp; linear_combination g1]
      exact div_ne_zero (neg_ne_zero.mpr hψ) (pow_ne_zero 2 hd0))
    (mul_ne_zero hd0 hψ)
    (by field_simp; rw [hMn]; linear_combination (Y * d ^ 3 - Y2) * g1)
    (by field_simp; linear_combination g2)
    (by field_simp; linear_combination g3)
  have en3 : (W a1 a3).toAffine.negY (N / ψ ^ 2 / lam ^ 2)
      ((-(lam * a1) * N / ψ ^ 2 - lam ^ 3 * a3 - Ω / ψ ^ 3) / lam ^ 3) =
        Ω / ψ ^ 3 / lam ^ 3 := by
    rw [negY_scaled' _ _ hl]; field_simp; ring
  refine ⟨en3 ▸ h₃, ?_⟩
  rw [three_nsmul_point, e₂', e₃]
  exact some_eq_some' _ _ _ _ rfl en3


/-- **Multiplication by three** in scaled coordinates (`A₁ = λa₁`, `A₃ = λ³a₃`):
`3 • (X/λ², Y/λ³) = (N(X)/ψ₃(X)²/λ², Ω(X, Y)/ψ₃(X)³/λ³)` when `D = 2Y + A₁X + A₃ ≠ 0` and
`ψ₃(X) ≠ 0`. -/
theorem three_nsmul_scaled (hl : lam ≠ 0) {X Y : F}
    (h : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3))
    (hD : 2 * Y + lam * a1 * X + lam ^ 3 * a3 ≠ 0)
    (hψ : psi3 (lam * a1) (lam ^ 3 * a3) X ≠ 0) :
    ∃ h₃ : (W a1 a3).toAffine.Nonsingular
        (npoly (lam * a1) (lam ^ 3 * a3) X / psi3 (lam * a1) (lam ^ 3 * a3) X ^ 2 / lam ^ 2)
        (omegaPoly (lam * a1) (lam ^ 3 * a3) X Y / psi3 (lam * a1) (lam ^ 3 * a3) X ^ 3 /
          lam ^ 3),
      3 • Point.some _ _ h = Point.some _ _ h₃ := by
  have hE := (equation_scaled_iff a1 a3 hl X Y).mp h.left
  exact three_nsmul_core a1 a3 hl h rfl hD hψ rfl rfl rfl rfl (G1 hE) (G2 hE) (G3 hE)

/-- `3 • P = R` once the tripling numerators match the coordinates of `R`. -/
theorem three_nsmul_eq (hl : lam ≠ 0) {X Y Xt Yt : F}
    (h : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3))
    (ht : (W a1 a3).toAffine.Nonsingular (Xt / lam ^ 2) (Yt / lam ^ 3))
    (hD : 2 * Y + lam * a1 * X + lam ^ 3 * a3 ≠ 0)
    (hψ : psi3 (lam * a1) (lam ^ 3 * a3) X ≠ 0)
    (hN : npoly (lam * a1) (lam ^ 3 * a3) X = Xt * psi3 (lam * a1) (lam ^ 3 * a3) X ^ 2)
    (hΩ : omegaPoly (lam * a1) (lam ^ 3 * a3) X Y = Yt * psi3 (lam * a1) (lam ^ 3 * a3) X ^ 3) :
    3 • Point.some _ _ h = Point.some _ _ ht := by
  obtain ⟨h₃, e⟩ := three_nsmul_scaled a1 a3 hl h hD hψ
  rw [e]
  exact some_eq_some' _ _ _ _ (by rw [hN]; field_simp) (by rw [hΩ]; field_simp)

omit [DecidableEq F] in
/-- `D ≠ 0` from a tangent-slope numerator: if `Mμ D = (3X² - A₁Y) ψ` with `ψ ≠ 0`, the point
cannot be `2`-torsion (at a nonsingular point `D` and `3X² - A₁Y` do not both vanish). -/
theorem D_ne_zero (hl : lam ≠ 0) {X Y ψ Mμ : F}
    (h : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3)) (hψ : ψ ≠ 0)
    (hM : Mμ * (2 * Y + lam * a1 * X + lam ^ 3 * a3) = (3 * X * X - lam * a1 * Y) * ψ) :
    2 * Y + lam * a1 * X + lam ^ 3 * a3 ≠ 0 := by
  intro hD
  rw [hD, mul_zero] at hM
  have h0 : 3 * X * X - lam * a1 * Y = 0 := (mul_eq_zero.mp hM.symm).resolve_right hψ
  rcases ((nonsingular_iff' _ _).mp h).2 with h1 | h2
  · apply h1; simp only [W_a₁, W_a₂, W_a₄]; field_simp; linear_combination (-1 : F) * h0
  · apply h2; simp only [W_a₁, W_a₃]; field_simp; linear_combination hD

end TripleFormula
end VasiuICM
