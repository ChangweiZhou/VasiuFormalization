import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Finsupp.Weight

/-! Actual finite homogeneous polynomial pieces. This is the finite-module
base term for projective-space Čech calculations, not a claim of projective
cohomology finiteness or a supplied finiteness hypothesis. -/
noncomputable section
universe u v
namespace VasiuICM
variable (R : Type u) [CommRing R] (σ : Type v) [Finite σ]

theorem polynomial_homogeneous_component_finite (n : ℕ) :
    Module.Finite R (MvPolynomial.homogeneousSubmodule σ R n) := by
  apply Module.Finite.of_fg
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single]
  apply Submodule.fg_span
  apply Set.Finite.image
  exact (Finsupp.finite_of_degree_le (σ := σ) n).subset
    (fun d hd => le_of_eq hd)

end VasiuICM
#print axioms VasiuICM.polynomial_homogeneous_component_finite
