import RequestProject.Vasiu.NativeAffineThreeTorsionDivision
import RequestProject.Vasiu.WeierstrassSplitThreeDivisionCubicRoots

/-! For an actual nonsingular point on a short equation, vanishing of the
native third division polynomial implies native order dividing three.
The tangent denominator is proved nonzero, not assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K]
local instance shortDivisionConverseDecidableEq : DecidableEq K := Classical.decEq K

theorem nativeShortThreeDivision_three_smul_eq_zero
    (W : WeierstrassCurve K) [W.IsShortNF] (h2 : (2 : K) ≠ 0)
    {x y : K} (hP : W.toAffine.Nonsingular x y) (hp : W.Ψ₃.eval x = 0) :
    3 • Point.some _ _ hP = 0 := by
  have he : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
    simpa [Affine.equation_iff, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
      W.a₃_of_isShortNF] using hP.1
  rw [WeierstrassSplitThreeDivisionCubicRoots.short_threeDivision_eval W] at hp
  have ht : (3 * x ^ 2 + W.a₄) ^ 2 = 3 * x * (2 * y) ^ 2 := by
    linear_combination -hp - 12 * x * he
  have hy0 : y ≠ 0 := by
    intro hy
    have hd : 3 * x ^ 2 + W.a₄ = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      simpa [hy] using! ht
    have hdx : W.toAffine.polynomialX.evalEval x y = 0 := by
      rw [Affine.evalEval_polynomialX]
      simp [W.a₁_of_isShortNF, W.a₂_of_isShortNF, hd]
    have hdy : W.toAffine.polynomialY.evalEval x y = 0 := by
      rw [Affine.evalEval_polynomialY]
      simp [W.a₁_of_isShortNF, W.a₃_of_isShortNF, hy]
    exact hP.2.elim (fun h => h hdx) (fun h => h hdy)
  have hy : y ≠ W.toAffine.negY x y := by
    intro hh
    have hz : 2 * y = 0 := by
      simp only [negY, W.a₁_of_isShortNF, W.a₃_of_isShortNF,
        zero_mul, sub_zero] at hh
      linear_combination hh
    exact (mul_ne_zero h2 hy0) hz
  have hs : W.toAffine.slope x x y y = (3 * x ^ 2 + W.a₄) / (2 * y) := by
    rw [slope_of_Y_ne rfl hy]
    simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      zero_mul, mul_zero, add_zero, sub_zero, negY]
    congr 1 <;> ring
  have hx : W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    rw [addX, hs]
    simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, zero_mul, add_zero, sub_zero]
    field_simp [hy0, h2]
    linear_combination ht
  have hdbl : Point.some _ _ hP + Point.some _ _ hP = -Point.some _ _ hP := by
    rw [Point.add_self_of_Y_ne hy, Point.neg_some, Point.some.injEq]
    refine ⟨hx, ?_⟩
    change W.toAffine.addY x x y (W.toAffine.slope x x y y) = W.toAffine.negY x y
    simp only [addY, negAddY, hx, sub_self, mul_zero, zero_add]
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul,
    hdbl, neg_add_cancel]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeShortThreeDivision_three_smul_eq_zero
