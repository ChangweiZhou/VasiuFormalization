import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

noncomputable section
universe u v
open Polynomial
namespace VasiuICM

/-- Native coordinate-ring algebra maps satisfy the literal mapped equation. -/
theorem weierstrass_coordinateAlgHom_equation
    {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
    (W : WeierstrassCurve.Affine R) (f : W.CoordinateRing →ₐ[R] B) :
    (W.map (algebraMap R B)).toAffine.polynomial.evalEval
      (f (AdjoinRoot.of W.polynomial X)) (f (AdjoinRoot.root W.polynomial)) = 0 := by
  have heval : f.toRingHom.comp (AdjoinRoot.of W.polynomial) =
      Polynomial.eval₂RingHom (algebraMap R B) (f (AdjoinRoot.of W.polynomial X)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change f (algebraMap R W.CoordinateRing r) = _
      simpa only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using! f.commutes r
    · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      rfl
  have hh := congrArg f (AdjoinRoot.eval₂_root W.polynomial)
  change f.toRingHom (W.polynomial.eval₂ (AdjoinRoot.of W.polynomial)
    (AdjoinRoot.root W.polynomial)) = f.toRingHom 0 at hh
  rw [Polynomial.hom_eval₂,heval,map_zero,Polynomial.eval₂_eval₂RingHom_apply] at hh
  rw [WeierstrassCurve.Affine.map_polynomial]
  exact hh

/-- The vertical first-order jet equation, before passing to a square-zero ring. -/
theorem weierstrass_vertical_firstJet_eval
    {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) (r s ε : R) :
    W.polynomial.evalEval r (s+ε) = W.polynomial.evalEval r s +
      W.polynomialY.evalEval r s * ε + ε^2 := by
  simp only [WeierstrassCurve.Affine.evalEval_polynomial,
    WeierstrassCurve.Affine.evalEval_polynomialY]
  ring

end VasiuICM
#print axioms VasiuICM.weierstrass_coordinateAlgHom_equation
#print axioms VasiuICM.weierstrass_vertical_firstJet_eval
