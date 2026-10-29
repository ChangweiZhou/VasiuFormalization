import RequestProject.Vasiu.DeuringThreeCandidateLaurentEquation
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-! Opaque native-equation conversion over an arbitrary scalar ring map. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R S : Type*} [CommRing R] [CommRing S]
theorem mapped_target_equation_of_coordinates (f : R →+* S) (a b : R) (X Y : S)
    (h : Y ^ 2 + f a * X * Y + f b * Y =
      X ^ 3 - 5 * f a * f b * X - f a ^ 3 * f b - 7 * f b ^ 2) :
    ((targetCurve a b).map f).toAffine.Equation X Y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map, targetCurve, map_zero, map_neg, map_mul, map_sub,
    map_pow, map_ofNat, zero_mul, add_zero]
  linear_combination h

#print axioms mapped_target_equation_of_coordinates
end VasiuICM.DeuringThreeCandidate
