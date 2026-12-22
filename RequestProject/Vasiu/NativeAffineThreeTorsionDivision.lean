import RequestProject.Vasiu.WeierstrassCubicAffineThreeDivision

/-! Native nonsingular affine three-torsion forces the native third division
polynomial to vanish. No reduction or tangent-unit hypothesis is supplied. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
  {x y : K} (hP : W.toAffine.Nonsingular x y)

local instance : DecidableEq K := Classical.decEq K

theorem nativeAffineThreeTorsion_double_eq_neg
    (h3 : 3 • (Point.some _ _ hP) = 0) :
    Point.some _ _ hP + Point.some _ _ hP = -Point.some _ _ hP := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul,
    two_nsmul, one_nsmul] using h3

theorem nativeAffineThreeTorsion_y_ne_negY
    (h3 : 3 • (Point.some _ _ hP) = 0) : y ≠ W.toAffine.negY x y := by
  intro hy
  have h2 := Point.add_self_of_Y_eq (h₁ := hP) hy
  have h := nativeAffineThreeTorsion_double_eq_neg W hP h3
  rw [h2] at h
  exact Point.some_ne_zero hP (neg_eq_zero.mp h.symm)

theorem nativeAffineThreeTorsion_tangent_ne_zero
    (h3 : 3 • (Point.some _ _ hP) = 0) : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
  have h := sub_ne_zero.mpr (nativeAffineThreeTorsion_y_ne_negY W hP h3)
  have he : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp only [WeierstrassCurve.Affine.negY]
    ring
  exact he ▸ h

theorem nativeAffineThreeTorsion_psiThree_eq_zero
    (h3 : 3 • (Point.some _ _ hP) = 0) : W.Ψ₃.eval x = 0 := by
  classical
  have hy := nativeAffineThreeTorsion_y_ne_negY W hP h3
  have hd := nativeAffineThreeTorsion_tangent_ne_zero W hP h3
  have hp := nativeAffineThreeTorsion_double_eq_neg W hP h3
  rw [Point.add_self_of_Y_ne hy, Point.neg_some, Point.some.injEq] at hp
  have hx := hp.1
  change W.toAffine.addX x x (W.toAffine.slope x x y y) = x at hx
  rw [WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy] at hx
  have he : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp only [WeierstrassCurve.Affine.negY]
    ring
  rw [he] at hx
  change ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃)) ^ 2 +
    W.a₁ * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃)) - W.a₂ - x - x = x at hx
  have clear (a b z n d : K) (hd : d ≠ 0)
      (h : (n / d) ^ 2 + a * (n / d) - b - z - z = z) :
      (3 * z + b) * d ^ 2 = n ^ 2 + a * n * d := by
    field_simp [hd] at h
    linear_combination -h
  exact eval_psiThree_eq_zero_of_cleared_tangent W hP.1
    (clear W.a₁ W.a₂ x _ _ hd hx)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeAffineThreeTorsion_double_eq_neg
#print axioms VasiuICM.WeierstrassCubic.nativeAffineThreeTorsion_y_ne_negY
#print axioms VasiuICM.WeierstrassCubic.nativeAffineThreeTorsion_tangent_ne_zero
#print axioms VasiuICM.WeierstrassCubic.nativeAffineThreeTorsion_psiThree_eq_zero
