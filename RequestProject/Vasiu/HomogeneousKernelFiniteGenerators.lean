import RequestProject.Vasiu.FiniteHomogeneousSubmoduleGenerators

noncomputable section
universe u v w v'
open DirectSum
namespace VasiuICM
variable {A : Type u} [Semiring A]
variable {M : Type v} [AddCommMonoid M] [Module A M]
variable {N : Type v'} [AddCommMonoid N] [Module A N]
variable {ι : Type w} [DecidableEq ι]
variable {σ : Type*} [SetLike σ M] [AddSubmonoidClass σ M]
variable {τ : Type*} [SetLike τ N] [AddSubmonoidClass τ N]
variable (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
variable (𝒩 : ι → τ) [DirectSum.Decomposition 𝒩]

/-- Component commutation of a literal linear map makes its actual kernel homogeneous. -/
theorem linearMap_kernel_isHomogeneous_of_components (f : M →ₗ[A] N)
    (hf : ∀ i x, f (DirectSum.decompose ℳ x i : M) =
      (DirectSum.decompose 𝒩 (f x) i : N)) :
    f.ker.IsHomogeneous ℳ := by
  intro i x hx
  change f (DirectSum.decompose ℳ x i : M) = 0
  rw [hf]
  have hx' : f x = 0 := hx
  rw [hx']
  simp

/-- A single finite graded syzygy step over a noetherian source module.
No assumption that the kernel is free or projective is made. -/
theorem linearMap_kernel_exists_finset_homogeneous_generators
    [IsNoetherian A M] (f : M →ₗ[A] N)
    (hf : ∀ i x, f (DirectSum.decompose ℳ x i : M) =
      (DirectSum.decompose 𝒩 (f x) i : N)) :
    ∃ s : Finset M, Submodule.span A (s : Set M) = f.ker ∧
      ∀ x ∈ s, ∃ i : ι, x ∈ ℳ i :=
  homogeneousSubmodule_exists_finset_generators ℳ f.ker
    (linearMap_kernel_isHomogeneous_of_components ℳ 𝒩 f hf)
    (IsNoetherian.noetherian f.ker)

end VasiuICM
#print axioms VasiuICM.linearMap_kernel_exists_finset_homogeneous_generators
