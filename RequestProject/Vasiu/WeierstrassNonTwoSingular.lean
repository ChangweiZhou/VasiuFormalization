import RequestProject.Vasiu.CubicZeroDiscriminantRepeatedRoot
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Native discriminant converse away from characteristic two, including characteristic three. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem weierstrass_exists_singular_of_discriminant_zero_two_ne_zero
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ = 0) (h2 : (2 : K) ≠ 0) :
    ∃ x y : K, W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧
      W.polynomialY.evalEval x y = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have h := mul_ne_zero h2 h2
    rw [show (2 : K)*2 = 4 by ring] at h
    exact h
  have ha : W.twoTorsionPolynomial.a ≠ 0 := h4
  have hd : W.twoTorsionPolynomial.discr = 0 := by rw [W.twoTorsionPolynomial_discr,hΔ,mul_zero]
  obtain ⟨x,hx,hdx⟩ := cubic_exists_root_derivative_of_discr_zero W.twoTorsionPolynomial ha hd
  have hT : 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ = 0 := by
    simpa only [WeierstrassCurve.twoTorsionPolynomial,Cubic.toPoly,
      eval_add,eval_mul,eval_pow,eval_C,eval_X] using hx
  have hD : 12*x^2 + 2*W.b₂*x + 2*W.b₄ = 0 := by
    convert hdx using 1 <;>
      simp [WeierstrassCurve.twoTorsionPolynomial,Cubic.toPoly,Polynomial.derivative_mul,
        Polynomial.derivative_pow] <;> ring
  let y := -(W.a₁*x+W.a₃)/2
  have heq : 4 * (y^2 + W.a₁*x*y + W.a₃*y -
      (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) = 0 := by
    have he : 4 * (y^2 + W.a₁*x*y + W.a₃*y -
        (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) =
        -(4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) := by
      dsimp [y,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      field_simp [h2]
      <;> ring
    rw [he,hT,neg_zero]
  have hpx : 4 * (W.a₁*y - (3*x^2+2*W.a₂*x+W.a₄)) = 0 := by
    have he : 4 * (W.a₁*y - (3*x^2+2*W.a₂*x+W.a₄)) =
        -(12*x^2+2*W.b₂*x+2*W.b₄) := by
      dsimp [y,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
      field_simp [h2]
      <;> ring
    rw [he,hD,neg_zero]
  refine ⟨x,y,?_,?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    exact (mul_eq_zero.mp heq).resolve_left h4
  · rw [WeierstrassCurve.Affine.evalEval_polynomialX]
    exact (mul_eq_zero.mp hpx).resolve_left h4
  · rw [WeierstrassCurve.Affine.evalEval_polynomialY]
    dsimp [y]
    field_simp [h2]
    <;> ring

end VasiuICM
#print axioms VasiuICM.weierstrass_exists_singular_of_discriminant_zero_two_ne_zero
