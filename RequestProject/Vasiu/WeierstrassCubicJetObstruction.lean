import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Smooth.Basic

/-! A cubic nilpotent jet detects a singular affine Weierstrass point in every
characteristic. No Jacobian-submersiveness or reducedness assumption is used. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM

/-- Every possible second-order correction to the vertical first-order tangent
has nonzero quadratic residual at a singular point. -/
theorem weierstrass_singular_vertical_jet_residual
    {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)
    (r s ε a b : R) (hε : ε^3 = 0)
    (hF : W.polynomial.evalEval r s = 0)
    (hX : W.polynomialX.evalEval r s = 0)
    (hY : W.polynomialY.evalEval r s = 0) :
    W.polynomial.evalEval (r+a*ε^2) (s+ε+b*ε^2) = ε^2 := by
  have h4 : ε^4 = 0 := by
    calc ε^4 = ε^3*ε := by ring
         _ = 0 := by rw [hε,zero_mul]
  have h5 : ε^5 = 0 := by
    calc ε^5 = ε^3*ε^2 := by ring
         _ = 0 := by rw [hε,zero_mul]
  have h6 : ε^6 = 0 := by
    calc ε^6 = ε^3*ε^3 := by ring
         _ = 0 := by rw [hε,zero_mul]
  calc
    W.polynomial.evalEval (r+a*ε^2) (s+ε+b*ε^2) =
        W.polynomial.evalEval r s + W.polynomialX.evalEval r s * a * ε^2 +
          W.polynomialY.evalEval r s * (ε+b*ε^2) + ε^2 := by
      simp only [WeierstrassCurve.Affine.evalEval_polynomial,
        WeierstrassCurve.Affine.evalEval_polynomialX,
        WeierstrassCurve.Affine.evalEval_polynomialY]
      ring_nf
      simp only [hε,h4,h5,h6,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
    _ = ε^2 := by rw [hF,hX,hY]; ring

/-- The canonical third-order polynomial jet has a nonzero square. -/
theorem cubic_jet_root_facts {K : Type u} [Field K] :
    (AdjoinRoot.root (X^3 : K[X]))^3 = 0 ∧
      (AdjoinRoot.root (X^3 : K[X]))^2 ≠ 0 := by
  constructor
  · have h := AdjoinRoot.mk_self (f := (X^3 : K[X]))
    simpa only [map_pow,AdjoinRoot.mk_X] using! h
  · have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt
      (f := (X^3 : K[X])) (monic_X.pow 3)
      (g := (X^2 : K[X])) (pow_ne_zero _ X_ne_zero)
      (by simp : (X^2 : K[X]).natDegree < (X^3 : K[X]).natDegree)
    simpa only [map_pow,AdjoinRoot.mk_X] using! h

/-- The square-generated ideal in the cubic jet is square-zero. -/
theorem cubic_jet_square_ideal_sq {K : Type u} [Field K] :
    (Ideal.span {(AdjoinRoot.root (X^3 : K[X]))^2})^2 = ⊥ := by
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_bot]
  have h := (cubic_jet_root_facts (K := K)).1
  calc ((AdjoinRoot.root (X^3 : K[X]))^2)^2 =
      (AdjoinRoot.root (X^3 : K[X]))^3 * AdjoinRoot.root (X^3 : K[X]) := by ring
       _ = 0 := by rw [h,zero_mul]

end VasiuICM
#print axioms VasiuICM.weierstrass_singular_vertical_jet_residual
#print axioms VasiuICM.cubic_jet_root_facts
#print axioms VasiuICM.cubic_jet_square_ideal_sq
