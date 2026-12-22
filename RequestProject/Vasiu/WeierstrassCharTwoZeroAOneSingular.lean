import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-! The characteristic-two a₁=0 branch of the geometric discriminant converse.
This uses the actual native Weierstrass polynomial and both partial derivatives. -/
noncomputable section
universe u
namespace VasiuICM
variable {K : Type u} [Field K] [IsAlgClosed K] [CharP K 2]

theorem weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_zero
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ = 0) (ha1 : W.a₁ = 0) :
    ∃ x y : K, W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧
      W.polynomialY.evalEval x y = 0 := by
  have ha3pow : W.a₃ ^ 4 = 0 := by
    simpa only [W.Δ_of_char_two,ha1,zero_pow (by decide : (4 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0),zero_mul,zero_add,add_zero] using hΔ
  have ha3 : W.a₃ = 0 := (eq_zero_of_pow_eq_zero ha3pow)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (by decide : 0 < (2 : ℕ))
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) (by decide : 0 < (2 : ℕ))
  refine ⟨x,y,?_,?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simpa only [ha1,ha3,zero_mul,add_zero] using! sub_eq_zero.mpr hy
  · rw [WeierstrassCurve.Affine.evalEval_polynomialX,ha1,zero_mul]
    linear_combination -3 * hx - (W.a₂*x + 2*W.a₄) * CharP.cast_eq_zero K 2
  · rw [WeierstrassCurve.Affine.evalEval_polynomialY,ha1,ha3]
    linear_combination y * CharP.cast_eq_zero K 2

end VasiuICM
#print axioms VasiuICM.weierstrass_exists_singular_of_discriminant_zero_charTwo_aOne_zero
