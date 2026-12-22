import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! # The original projective addition agrees with the affine point group

The proof reuses the actual affine-section secant, tangent and opposite-point
theorems. No new projective group law or torsion presentation is introduced.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]

theorem affinePointToSection_zero_eq : affinePointToSection W 0 =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.one (𝟙 _) := by
  apply Subtype.ext
  change yOriginSection W = (𝟙 _) ≫ yOriginSection W
  exact (Category.id_comp _).symm

private theorem affineEquationSection_add_secant {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    affineAlgSectionPair W (affineEquationAlgHom W h₁.1) (affineEquationAlgHom W h₂.1) ≫
      projectiveAddition W =
      (affinePointToSection W (.some _ _ h₁ + .some _ _ h₂)).1 := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, affinePointToSection_some]
  apply affineAlgSection_add_secant
  · simpa only [affineEquationAlgHom_X] using! (sub_ne_zero.mpr hx).isUnit
  · simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y,
      WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addX]
    field_simp [sub_ne_zero.mpr hx]
    <;> ring
  · simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y,
      WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    field_simp [sub_ne_zero.mpr hx]
    <;> ring

private theorem affineEquationSection_double {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ W.toAffine.negY x y) :
    affineAlgSectionPair W (affineEquationAlgHom W h.1) (affineEquationAlgHom W h.1) ≫
      projectiveAddition W =
      (affinePointToSection W (.some _ _ h + .some _ _ h)).1 := by
  have hd : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hd
    apply hy
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hd
  have hs : W.toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
        (2 * y + W.a₁ * x + W.a₃) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    congr 1
    simp only [WeierstrassCurve.Affine.negY]
    ring
  let s := W.toAffine.slope x x y y
  let d := 2 * y + W.a₁ * x + W.a₃
  let n := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hsd : s * d = n := by
    dsimp only [s, d, n]
    rw [hs, div_mul_cancel₀ _ hd]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy, affinePointToSection_some]
  apply affineAlgSection_double_tangent
  · simpa only [affineEquationAlgHom_X, affineEquationAlgHom_Y] using! hd.isUnit
  · simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y,
      WeierstrassCurve.Affine.addX]
    change (s ^ 2 + W.a₁ * s - W.a₂ - x - x + 2 * x + W.a₂) * d ^ 2 =
      n ^ 2 + W.a₁ * n * d
    calc
      _ = (s * d) ^ 2 + W.a₁ * (s * d) * d := by ring
      _ = _ := by rw [hsd]
  · simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    let z := W.toAffine.addX x x s
    change (-(s * (z - x) + y) - W.a₁ * z - W.a₃ + W.a₁ * z + W.a₃ + y) * d =
      -n * (z - x)
    calc
      _ = -(s * d) * (z - x) := by ring
      _ = _ := by rw [hsd]

/-- Addition on field-valued affine points is the existing projective scheme addition. -/
theorem affinePointToSection_add (P Q : W.toAffine.Point) :
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.mul (𝟙 _)
      (affinePointToSection W P) (affinePointToSection W Q) =
      affinePointToSection W (P + Q) := by
  cases P with
  | zero =>
    change (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.mul (𝟙 _)
      (affinePointToSection W (0 : W.toAffine.Point)) (affinePointToSection W Q) =
        affinePointToSection W (0 + Q)
    rw [zero_add, affinePointToSection_zero_eq W, RelativeGroupLaw.one_mul]
  | @some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.mul (𝟙 _)
        (affinePointToSection W (.some _ _ h₁)) (affinePointToSection W (0 : W.toAffine.Point)) =
          affinePointToSection W (.some _ _ h₁ + 0)
      rw [add_zero, affinePointToSection_zero_eq W, RelativeGroupLaw.mul_one]
    | @some x₂ y₂ h₂ =>
      apply Subtype.ext
      change affineAlgSectionPair W (affineEquationAlgHom W h₁.1)
        (affineEquationAlgHom W h₂.1) ≫ projectiveAddition W = _
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hy : y₁ = W.toAffine.negY x₁ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy, affinePointToSection_zero]
          apply affineAlgSection_add_opposite
          · simp only [affineEquationAlgHom_X]
          · simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y]
            simp only [WeierstrassCurve.Affine.negY] at hy
            linear_combination hy
        · have he := WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl
          have heq : y₁ = y₂ := he.resolve_right hy
          subst y₂
          exact affineEquationSection_double W h₁ hy
      · exact affineEquationSection_add_secant W h₁ h₂ hx

end VasiuICM.WeierstrassCubic
