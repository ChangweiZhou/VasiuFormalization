import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A]
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  (Q : Submodule A M) (Q' : Submodule A N)

theorem normalMorphism_submodule_comp_eq_id
    (f : M →ₗ[A] N) (h : N →ₗ[A] M)
    (fq : Q →ₗ[A] Q') (hq : Q' →ₗ[A] Q)
    (hf : ∀ q : Q, (fq q : N) = f (q : M))
    (hh : ∀ q : Q', (hq q : M) = h (q : N))
    (hl : h.comp f = LinearMap.id) : hq.comp fq = LinearMap.id := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  exact (hh (fq q)).trans ((congrArg h (hf q)).trans (LinearMap.congr_fun hl (q : M)))

end VasiuICM
