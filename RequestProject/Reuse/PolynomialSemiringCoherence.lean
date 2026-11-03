import RequestProject.Reuse.LocalizationPolynomialCoherence
noncomputable section
namespace VasiuICM

theorem polynomial_ring_toSemiring (A : Type*) [Ring A] :
    (Polynomial.ring (R := A)).toSemiring = Polynomial.semiring (R := A) := by
  rfl

theorem polynomial_commRing_toSemiring (A : Type*) [CommRing A] :
    (Polynomial.commRing (R := A)).toCommSemiring.toSemiring = Polynomial.semiring (R := A) := by
  rfl
end VasiuICM
#print axioms VasiuICM.polynomial_ring_toSemiring
#print axioms VasiuICM.polynomial_commRing_toSemiring
