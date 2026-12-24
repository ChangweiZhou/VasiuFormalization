import RequestProject.Reuse.LocalizationPolynomialCoherence
noncomputable section
namespace VasiuICM

-- Mathlib Dec 2026: `Polynomial R` is now `AddMonoidAlgebra R ℕ`, whose ring instances have
-- other names; the coherence is stated for the instances that `A[X]` carries.
theorem polynomial_ring_toSemiring (A : Type*) [Ring A] :
    (inferInstance : Ring (Polynomial A)).toSemiring = (inferInstance : Semiring (Polynomial A)) := by
  rfl

theorem polynomial_commRing_toSemiring (A : Type*) [CommRing A] :
    (inferInstance : CommRing (Polynomial A)).toCommSemiring.toSemiring =
      (inferInstance : Semiring (Polynomial A)) := by
  rfl
end VasiuICM
#print axioms VasiuICM.polynomial_ring_toSemiring
#print axioms VasiuICM.polynomial_commRing_toSemiring
