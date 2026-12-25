import RequestProject.Vasiu.StandardModularFineLevelThreeFieldClassification
import RequestProject.Vasiu.StandardModularFieldClassifierUniqueness

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

/-!
# The level-three normal form in explicit coordinates

The normalising change of variables of a short Weierstrass curve with a level-three basis is
unique, and it is the explicit composite of the Deuring translation and shear with the scaling
`u⁻¹ = (3x² - a₁y) / (a₁²y + 6xy + 3a₃x)`. So the coordinates of the fine level-three point and
of any further point are rational functions, with nonvanishing denominators, of the coordinates of
the curve and of its points.
-/
noncomputable section
namespace VasiuICM.StandardModularFineLevelThreeScheme
open WeierstrassCurve WeierstrassCurve.Affine

section
variable {K : Type*} [Field K] [CharZero K]

theorem param_of_deuring_explicit {a1 a3 x y : K}
    (ha3 : a3 ≠ 0) (hsm : a1 ^ 3 - 27 * a3 ≠ 0) (hx : x ≠ 0)
    (hcurve : y ^ 2 + a1 * x * y + a3 * y = x ^ 3)
    (hpsi : 3 * x ^ 3 + a1 ^ 2 * x ^ 2 + 3 * a1 * a3 * x + 3 * a3 ^ 2 = 0) :
    a1 ^ 2 * y + 6 * x * y + 3 * a3 * x ≠ 0 ∧ 3 * x ^ 2 - a1 * y ≠ 0 ∧
    ∃ (beta gamma : K) (V : VariableChange K),
      IsAdmissibleParam beta gamma ∧
        V • deuringCurve a1 a3 = paramCurve beta gamma ∧
        variableChangeX V 0 = 0 ∧ variableChangeY V 0 0 = 0 ∧
        variableChangeX V x = gamma ∧ variableChangeY V x y = beta + gamma ∧
        ((V.u⁻¹ : Kˣ) : K) = (3 * x ^ 2 - a1 * y) / (a1 ^ 2 * y + 6 * x * y + 3 * a3 * x) ∧
        V.r = 0 ∧ V.s = 0 ∧ V.t = 0 := by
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
    simpa only [paramA3] using! hA3
  have hquad : 3 * (v ^ 3 * y - v ^ 2 * x) ^ 2
      + 3 * (v ^ 3 * y - v ^ 2 * x) * (v ^ 2 * x) + (v ^ 2 * x) ^ 2 = 0 := by
    have h : (v ^ 2 * x) * (3 * (v ^ 3 * y - v ^ 2 * x) ^ 2
        + 3 * (v ^ 3 * y - v ^ 2 * x) * (v ^ 2 * x) + (v ^ 2 * x) ^ 2) = 0 := by
      linear_combination -hpt - (v ^ 2 * x) * (v ^ 3 * y) * hgam1 - (v ^ 3 * y) * hA3'
    exact (mul_eq_zero.mp h).resolve_left hgamne
  refine ⟨hDne, hNne, v ^ 3 * y - v ^ 2 * x, v ^ 2 * x, V,
    ⟨by linear_combination (-(v ^ 2 * x)) * hquad, hgamne, hA3ne, ?_⟩, ?_, ?_, ?_, ?_, ?_, hu, hr, hs, ht⟩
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

/-- A normalising change of variables is unique. -/
theorem normalization_unique {W : WeierstrassCurve K} {x0 y0 x1 y1 : K}
    {beta gamma beta' gamma' : K} (h : IsAdmissibleParam beta gamma) {V V' : VariableChange K}
    (hV : V • W = paramCurve beta gamma)
    (hV0x : variableChangeX V x0 = 0) (hV0y : variableChangeY V x0 y0 = 0)
    (hV1x : variableChangeX V x1 = gamma) (hV1y : variableChangeY V x1 y1 = beta + gamma)
    (hV' : V' • W = paramCurve beta' gamma')
    (hV'0x : variableChangeX V' x0 = 0) (hV'0y : variableChangeY V' x0 y0 = 0)
    (hV'1x : variableChangeX V' x1 = gamma') (hV'1y : variableChangeY V' x1 y1 = beta' + gamma') :
    V' = V := by
  obtain ⟨hb, hg⟩ := param_eq_of_variableChange h hV hV0x hV0y hV1x hV1y hV' hV'0x hV'0y hV'1x hV'1y
  subst hb hg
  have hcomp : (V' * V⁻¹) • paramCurve beta' gamma' = paramCurve beta' gamma' := by
    rw [← hV, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    exact hV'.trans hV.symm
  have hX : ∀ t : K, variableChangeX (V' * V⁻¹) (variableChangeX V t) = variableChangeX V' t := by
    intro t
    rw [variableChangeX_mul, variableChangeX_inv]
  have hY : ∀ t s : K, variableChangeY (V' * V⁻¹) (variableChangeX V t)
      (variableChangeY V t s) = variableChangeY V' t s := by
    intro t s
    rw [variableChangeY_mul, variableChangeX_inv, variableChangeY_inv]
  have e1 : variableChangeX (V' * V⁻¹) 0 = 0 := by
    have := hX x0; rw [hV0x, hV'0x] at this; exact this
  have e2 : variableChangeY (V' * V⁻¹) 0 0 = 0 := by
    have := hY x0 y0; rw [hV0x, hV0y, hV'0y] at this; exact this
  have e3 : variableChangeX (V' * V⁻¹) gamma' = gamma' := by
    have := hX x1; rw [hV1x, hV'1x] at this; exact this
  have e4 : variableChangeY (V' * V⁻¹) gamma' (beta' + gamma') = beta' + gamma' := by
    have := hY x1 y1; rw [hV1x, hV1y, hV'1y] at this; exact this
  obtain ⟨h1, -, -⟩ := param_rigidity h.rel h.gamma_ne h.a3_ne h.smooth_ne (V' * V⁻¹) hcomp
    e1 e2 e3 e4
  exact mul_inv_eq_one.mp h1

/-- **Explicit normal form.** For a Weierstrass curve with a level-three basis `(x₀, y₀)`,
`(x₁, y₁)`, the normalising change of variables acts on coordinates by
`x ↦ v² (x - x₀)` and `y ↦ v³ (y - s (x - x₀) - y₀)`, where `s` is the tangent slope at the first
point and `v` is the explicit quotient below, whose denominator does not vanish. -/
theorem explicit_normalization [DecidableEq K] {W : WeierstrassCurve K} {x0 y0 x1 y1 : K}
    (hd : W.Δ ≠ 0)
    (hP : W.toAffine.Nonsingular x0 y0) (hPorder : addOrderOf (Point.some _ _ hP) = 3)
    (hQ : W.toAffine.Nonsingular x1 y1) (hQorder : addOrderOf (Point.some _ _ hQ) = 3)
    (hne : x1 ≠ x0) :
    let s := W.toAffine.slope x0 x0 y0 y0
    let A1 := W.a₁ + 2 * s
    let A3 := W.a₃ + W.a₁ * x0 + 2 * y0
    let x' := x1 - x0
    let y' := y1 - s * (x1 - x0) - y0
    A3 ≠ 0 ∧ A1 ^ 2 * y' + 6 * x' * y' + 3 * A3 * x' ≠ 0 ∧
    ∃ (beta gamma : K) (V : VariableChange K), IsAdmissibleParam beta gamma ∧
      V • W = paramCurve beta gamma ∧
      variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
      variableChangeX V x1 = gamma ∧ variableChangeY V x1 y1 = beta + gamma ∧
      (∀ x, variableChangeX V x =
        ((3 * x' ^ 2 - A1 * y') / (A1 ^ 2 * y' + 6 * x' * y' + 3 * A3 * x')) ^ 2 * (x - x0)) ∧
      (∀ x y, variableChangeY V x y =
        ((3 * x' ^ 2 - A1 * y') / (A1 ^ 2 * y' + 6 * x' * y' + 3 * A3 * x')) ^ 3 *
          (y - s * (x - x0) - y0)) := by
  intro s A1 A3 x' y'
  obtain ⟨hy, htangent, -⟩ := tangent_of_addOrderOf_three hP hPorder
  have heq : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0
      = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x0 y0).mp hP.1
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
    change W.toAffine.slope x0 x0 y0 y0 * _ = _
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hTsub]
    exact div_mul_cancel₀ _ hT
  have htan : s ^ 2 + W.a₁ * s - W.a₂ - 3 * x0 = 0 := by
    rw [WeierstrassCurve.Affine.addX] at htangent
    linear_combination htangent
  let V0 := deuringVariableChange x0 y0 s
  have hV0 : V0 • W = deuringCurve A1 A3 := deuringVariableChange_smul heq hs htan
  have hV0x : ∀ x : K, variableChangeX V0 x = x - x0 := fun x => by simp [V0]
  have hV0y : ∀ x y : K, variableChangeY V0 x y = y - s * (x - x0) - y0 := fun x y => by simp [V0]
  have hx0 : variableChangeX V0 x0 = 0 := by rw [hV0x]; ring
  have hy00 : variableChangeY V0 x0 y0 = 0 := by rw [hV0y]; ring
  have hx'ne : x' ≠ 0 := sub_ne_zero.mpr hne
  have hdelta : A3 ^ 3 * (A1 ^ 3 - 27 * A3) ≠ 0 := by
    rw [← deuringCurve_Δ, ← hV0, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (V0.u⁻¹).ne_zero) hd
  have hsm : A1 ^ 3 - 27 * A3 ≠ 0 := fun h => hdelta (by rw [h, mul_zero])
  have hxx : variableChangeX V0 x1 = x' := hV0x x1
  have hyy : variableChangeY V0 x1 y1 = y' := hV0y x1 y1
  have heqn : (deuringCurve A1 A3).toAffine.Equation x' y' := by
    rw [← hV0, ← hxx, ← hyy]
    exact variableChange_equation hQ.1
  have hcurve : y' ^ 2 + A1 * x' * y' + A3 * y' = x' ^ 3 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x' y').mp heqn
    simp only [deuringCurve] at h1
    linear_combination h1
  obtain ⟨hyQ, htanQ, -⟩ := tangent_of_addOrderOf_three hQ hQorder
  have hy' : y' ≠ (deuringCurve A1 A3).toAffine.negY x' y' := by
    rw [← hV0, ← hxx, ← hyy]
    exact variableChange_Y_ne hyQ
  have htan' : (deuringCurve A1 A3).toAffine.addX x' x'
      ((deuringCurve A1 A3).toAffine.slope x' x' y' y') = x' := by
    rw [← hV0, ← hxx, ← hyy]
    exact variableChange_tangent hyQ htanQ
  have hpsi := deuring_cubic_of_tangent hx'ne heqn hy' htan'
  obtain ⟨hDD, -, beta, gamma, V1, hadm, hV1curve, hV11, hV12, hV13, hV14, hu, hr, hs1, ht⟩ :=
    param_of_deuring_explicit (fun h => hdelta (by rw [h]; ring)) hsm hx'ne hcurve hpsi
  refine ⟨hT, hDD, beta, gamma, V1 * V0, hadm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul, hV0]; exact hV1curve
  · rw [variableChangeX_mul, hx0, hV11]
  · rw [variableChangeY_mul, hx0, hy00, hV12]
  · rw [variableChangeX_mul, hxx, hV13]
  · rw [variableChangeY_mul, hxx, hyy, hV14]
  · intro x
    rw [variableChangeX_mul, hV0x]
    simp only [variableChangeX, hr, sub_zero]
    rw [hu]
  · intro x y
    rw [variableChangeY_mul, hV0x, hV0y]
    simp only [variableChangeY, hr, hs1, ht, sub_zero, zero_mul]
    rw [hu]

end
end VasiuICM.StandardModularFineLevelThreeScheme
#print axioms VasiuICM.StandardModularFineLevelThreeScheme.param_of_deuring_explicit
#print axioms VasiuICM.StandardModularFineLevelThreeScheme.explicit_normalization
#print axioms VasiuICM.StandardModularFineLevelThreeScheme.normalization_unique
