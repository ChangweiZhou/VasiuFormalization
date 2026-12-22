import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Submodule.Basic

/-! Inverse compatibility for linear equivalences of normal presentations.
The submodules and semilinear operators are arbitrary.
-/

namespace VasiuICM

variable {A : Type*} [CommRing A] (σ : A →+* A)
  {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N]

theorem normalMorphism_inverse_compatibility
    (Q : Submodule A M) (Q' : Submodule A N)
    (D : Q →ₛₗ[σ] M) (D' : Q' →ₛₗ[σ] N)
    (F : M →ₛₗ[σ] M) (F' : N →ₛₗ[σ] N)
    (g : M ≃ₗ[A] N) (gq : Q ≃ₗ[A] Q')
    (hg : ∀ q : Q, (gq q : N) = g (q : M))
    (hgD : ∀ q : Q, g (D q) = D' (gq q))
    (hgF : ∀ v : M, g (F v) = F' (g v)) :
    (∀ q : Q', (gq.symm q : M) = g.symm (q : N)) ∧
    (∀ q : Q', g.symm (D' q) = D (gq.symm q)) ∧
    (∀ v : N, g.symm (F' v) = F (g.symm v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    apply g.injective
    simpa only [g.apply_symm_apply, gq.apply_symm_apply] using!
      (hg (gq.symm q)).symm
  · intro q
    apply g.injective
    simpa only [g.apply_symm_apply, gq.apply_symm_apply] using!
      (hgD (gq.symm q)).symm
  · intro v
    apply g.injective
    simpa only [g.apply_symm_apply] using! (hgF (g.symm v)).symm

end VasiuICM

