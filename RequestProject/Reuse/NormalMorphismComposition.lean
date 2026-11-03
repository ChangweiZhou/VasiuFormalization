import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N P : Type*) [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  (Q : Submodule A M) (Q' : Submodule A N) (Q'' : Submodule A P)

theorem normalMorphism_comp_coe
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (fq : Q →ₗ[A] Q') (gq : Q' →ₗ[A] Q'')
    (hf : ∀ q : Q, (fq q : N) = f (q : M))
    (hg : ∀ q : Q', (gq q : P) = g (q : N)) (q : Q) :
    ((gq.comp fq) q : P) = (g.comp f) (q : M) := by
  change (gq (fq q) : P) = g (f (q : M))
  rw [hg, hf]

theorem normalMorphism_comp_divided
    (D : Q →ₛₗ[σ] M) (D' : Q' →ₛₗ[σ] N) (D'' : Q'' →ₛₗ[σ] P)
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (fq : Q →ₗ[A] Q') (gq : Q' →ₗ[A] Q'')
    (hf : f.comp D = D'.comp fq) (hg : g.comp D' = D''.comp gq) :
    (g.comp f).comp D = D''.comp (gq.comp fq) := by
  apply LinearMap.ext
  intro q
  change g (f (D q)) = D'' (gq (fq q))
  exact (congrArg g (LinearMap.congr_fun hf q)).trans (LinearMap.congr_fun hg (fq q))

theorem normalMorphism_comp_frobenius
    (F : M →ₛₗ[σ] M) (F' : N →ₛₗ[σ] N) (F'' : P →ₛₗ[σ] P)
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : f.comp F = F'.comp f) (hg : g.comp F' = F''.comp g) :
    (g.comp f).comp F = F''.comp (g.comp f) := by
  apply LinearMap.ext
  intro v
  change g (f (F v)) = F'' (g (f v))
  exact (congrArg g (LinearMap.congr_fun hf v)).trans (LinearMap.congr_fun hg (f v))

end VasiuICM
