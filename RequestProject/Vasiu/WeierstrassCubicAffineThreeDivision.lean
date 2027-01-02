import RequestProject.Vasiu.WeierstrassCubicAffineTangentConverse
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.External.FLT.DivisionPolynomialTorsion.DivisionPolynomials

/-! # Actual three-torsion forces the division relation over every base ring

The actual projective double/inverse equality supplies the tangent equation.
The polynomial identity `WeierstrassCurve.C_Ψ₃_eq` then gives exact vanishing,
including over nonreduced rings. That identity is imported unchanged from the
Apache-2.0 Anthropic FLT port, pinned at
6e837e75355538c7f80bab5b956861e86c4eacc2; see its retained source header.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The accepted universal polynomial identity converts the cleared tangent
X equation into the exact third-division relation. -/
theorem eval_psiThree_eq_zero_of_cleared_tangent {x y : A}
    (heq : W.toAffine.Equation x y)
    (hX : (3 * x + W.a₂) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
      W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        (2 * y + W.a₁ * x + W.a₃)) : W.Ψ₃.eval x = 0 := by
  have hp := W.C_Ψ₃_eq_FLT
  rw [W.C_Ψ₂Sq] at hp
  have h := congrArg (Polynomial.evalEval x y) hp
  have hz : W.toAffine.polynomial.evalEval x y = 0 := heq
  simp only [evalEval_sub, evalEval_add, evalEval_mul, evalEval_pow,
    evalEval_natCast, evalEval_CC, evalEval_C, eval_X, eval_C,
    WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY,
    WeierstrassCurve.Affine.evalEval_polynomialX, hz, mul_zero, sub_zero] at h
  have hthree : (3 : A[X][Y]).evalEval x y = (3 : A) := by
    simp [Polynomial.evalEval]
  rw [hthree] at h
  linear_combination h + hX

/-- An equality in the original projective group law, with a unit tangent
denominator, forces exact vanishing of the original third division polynomial. -/
theorem prePsi_three_eq_zero_of_double_eq_inverse [W.IsElliptic]
    (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (he : affineAlgSectionPair W f f ≫ projectiveAddition W =
      affineAlgSection W f ≫ projectiveNegation W) :
    (W.preΨ 3).eval (f (affineX W)) = 0 := by
  rw [WeierstrassCurve.preΨ_three]
  exact eval_psiThree_eq_zero_of_cleared_tangent W
    (affineCoordinateAlgHom_equation W f)
    (AffineTangentConverse.cleared_tangent_X_of_double_eq_inverse W f hd he)

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.prePsi_three_eq_zero_of_double_eq_inverse
