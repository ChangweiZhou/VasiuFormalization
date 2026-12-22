import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Descend the literal third-division factorization along the fraction-field
map once the actual four roots have integral lifts. No existence of roots or
integral lifts is assumed implicitly. -/
namespace VasiuICM
open Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem threeDivision_factorization_integral_descent (W : WeierstrassCurve R)
    (xs : Fin 4 → R)
    (h : (W.baseChange K).Ψ₃ = C 3 * ∏ i, (X - C (algebraMap R K (xs i)))) :
    W.Ψ₃ = C 3 * ∏ i, (X - C (xs i)) := by
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Ψ₃, Polynomial.map_prod, map_ofNat] using! h

end VasiuICM
#print axioms VasiuICM.threeDivision_factorization_integral_descent
