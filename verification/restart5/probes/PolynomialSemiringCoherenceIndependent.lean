import RequestProject.Reuse.PolynomialSemiringCoherence
noncomputable section
namespace VasiuICM

example (A : Type*) [Ring A] :
    (Polynomial.ring (R := A)).toSemiring = Polynomial.semiring (R := A) := VasiuICM.polynomial_ring_toSemiring A

example (A : Type*) [CommRing A] :
    (Polynomial.commRing (R := A)).toCommSemiring.toSemiring = Polynomial.semiring (R := A) := VasiuICM.polynomial_commRing_toSemiring A
end VasiuICM
#print axioms VasiuICM.polynomial_ring_toSemiring
#print axioms VasiuICM.polynomial_commRing_toSemiring
