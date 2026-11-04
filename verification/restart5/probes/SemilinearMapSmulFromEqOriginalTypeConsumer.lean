import RequestProject.Reuse.SemilinearMapSmulFromEq
namespace VasiuICM
example
    {R : Type*} {S : Type*} [Semiring R] [Semiring S]
    {M : Type*} {N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N] {σ : R →+* S}
    {g : M →ₛₗ[σ] N} {b : R} {x : M} {y : N} (h : g x = y) :
    g (b • x) = σ b • y :=
  semilinear_map_smul_eq_of_eq h
end VasiuICM
