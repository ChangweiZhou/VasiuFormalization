import RequestProject.Vasiu.WeierstrassCharTwoZeroAOneSingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The remaining characteristic-two branch of the native discriminant converse. -/
noncomputable section
universe u
namespace VasiuICM
variable {K : Type u} [Field K] [CharP K 2]

theorem weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_ne_zero
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ = 0) (ha1 : W.a₁ ≠ 0) :
    ∃ x y : K, W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧
      W.polynomialY.evalEval x y = 0 := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  let x := W.a₃ / W.a₁
  let y := (x^2 + W.a₄) / W.a₁
  have hx : W.a₁*x = W.a₃ := by dsimp [x]; field_simp [ha1]
  have hy : W.a₁*y = x^2 + W.a₄ := by dsimp [y]; field_simp [ha1]
  have hid : W.a₁^6 * (y^2 + W.a₁*x*y + W.a₃*y -
      (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) =
      W.Δ + 2*(-W.a₁^6*W.a₆ - W.a₁^4*W.a₂*W.a₃^2 + W.a₁^2*W.a₃^2*W.a₄) := by
    rw [W.Δ_of_char_two,W.b₈_of_char_two]
    dsimp [x,y]
    field_simp [ha1]
    <;> ring
  have heq : y^2 + W.a₁*x*y + W.a₃*y -
      (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) = 0 := by
    apply (mul_eq_zero.mp (show W.a₁^6 * _ = 0 by
      rw [hid,hΔ,h2]; simp)).resolve_left
    exact pow_ne_zero _ ha1
  refine ⟨x,y,?_,?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']; exact heq
  · rw [WeierstrassCurve.Affine.evalEval_polynomialX,hy]
    linear_combination -(x^2 + W.a₂*x) * CharP.cast_eq_zero K 2
  · rw [WeierstrassCurve.Affine.evalEval_polynomialY,hx]
    linear_combination (y + W.a₃) * CharP.cast_eq_zero K 2

theorem weierstrass_exists_singular_of_discriminant_zero_charTwo
    [IsAlgClosed K] (W : WeierstrassCurve.Affine K) (hΔ : W.Δ = 0) :
    ∃ x y : K, W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧
      W.polynomialY.evalEval x y = 0 := by
  by_cases ha1 : W.a₁ = 0
  · exact weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_zero W hΔ ha1
  · exact weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_ne_zero W hΔ ha1

end VasiuICM
#print axioms VasiuICM.weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_ne_zero
#print axioms VasiuICM.weierstrass_exists_singular_of_discriminant_zero_charTwo
