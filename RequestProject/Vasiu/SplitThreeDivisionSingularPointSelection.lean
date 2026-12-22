import RequestProject.Vasiu.WeierstrassSingularShortNormalForms
import RequestProject.Vasiu.WeierstrassSplitThreeDivisionCubicRoots

/-! Literal splitting selects an actual listed point above the rational node.
No smooth-specialization homomorphism or formal-kernel assertion is used. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.SplitThreeDivisionSingularPointSelection
open WeierstrassCurve Polynomial WeierstrassSingularShortNormalForms
open WeierstrassSplitThreeDivisionCubicRoots
variable {F : Type*} [Field F]

theorem exists_singular_listed_point (W : WeierstrassCurve F) [W.IsShortNF]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0) (xs ys : Fin 4 → F)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (he : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    ∃ i, ¬ W.toAffine.Nonsingular (xs i) (ys i) := by
  obtain ⟨r, _, hr⟩ := short_exists_node W h2 h3 hΔ hc
  have ha : W.a₄ = -3 * r ^ 2 := by
    have h := congrArg WeierstrassCurve.a₄ hr
    simp only [variableChange_a₄, Units.val_one, inv_one, one_pow, one_mul,
      node, W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      zero_mul, mul_zero, add_zero, sub_zero] at h
    linear_combination h
  have hb : W.a₆ = 2 * r ^ 3 := by
    have h := congrArg WeierstrassCurve.a₆ hr
    simp only [variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul,
      node, W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      zero_mul, mul_zero, zero_pow, add_zero, sub_zero] at h
    rw [ha] at h
    linear_combination h
  have hp : W.Ψ₃.eval r = 0 := by
    rw [short_threeDivision_eval W, ha, hb]
    ring
  have hprod : (∏ i : Fin 4, (r - xs i)) = 0 := by
    have hv : W.Ψ₃.eval r = 3 * ∏ i : Fin 4, (r - xs i) := by
      simp only [hs, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [hv] at hp
    exact (mul_eq_zero.mp hp).resolve_left h3
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hx : xs i = r := (sub_eq_zero.mp hi).symm
  have hy : ys i = 0 := by
    have h := (Affine.equation_iff (xs i) (ys i)).mp (he i)
    simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      zero_mul, zero_add, add_zero, hx, ha, hb] at h
    have hz : ys i ^ 2 = 0 := by linear_combination h
    exact eq_zero_of_pow_eq_zero hz
  refine ⟨i, ?_⟩
  intro hn
  have hdx : W.toAffine.polynomialX.evalEval (xs i) (ys i) = 0 := by
    rw [Affine.evalEval_polynomialX]
    simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, hx, hy, ha,
      zero_mul, mul_zero, zero_add, add_zero]
    ring
  have hdy : W.toAffine.polynomialY.evalEval (xs i) (ys i) = 0 := by
    rw [Affine.evalEval_polynomialY]
    simp [W.a₁_of_isShortNF, W.a₃_of_isShortNF, hy]
  exact hn.2.elim (fun h => h hdx) (fun h => h hdy)

end VasiuICM.SplitThreeDivisionSingularPointSelection
#print axioms VasiuICM.SplitThreeDivisionSingularPointSelection.exists_singular_listed_point
