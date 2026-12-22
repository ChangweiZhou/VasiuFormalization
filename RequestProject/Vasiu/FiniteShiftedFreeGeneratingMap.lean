import RequestProject.Vasiu.FiniteShiftedFreeDecomposition
import RequestProject.Vasiu.HomogeneousMapComponentCommutation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [Ring A]
variable {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) [DirectSum.Decomposition 𝒜]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable {τ : Type*} [SetLike τ M] [AddSubgroupClass τ M]
variable (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
variable {J : Type w} [Fintype J] (d : J → ℤ) (g : J → M)

theorem shiftedFreeGeneratingMap_homogeneous (hg : ∀ j, g j ∈ ℳ (d j))
    (n : ℤ) (x : J → A) (hx : x ∈ shiftedFreePiece 𝒜 d n) :
    Fintype.linearCombination A g x ∈ ℳ n := by
  rw [Fintype.linearCombination_apply]
  apply sum_mem
  intro j hj
  simpa only [vadd_eq_add,sub_add_cancel] using!
    (SetLike.GradedSMul.smul_mem (hx j) (hg j))

/-- Component commutation for the actual finite homogeneous generating map. -/
theorem shiftedFreeGeneratingMap_decompose (hg : ∀ j, g j ∈ ℳ (d j))
    (n : ℤ) (x : J → A) :
    Fintype.linearCombination A g
      (DirectSum.decompose (shiftedFreePiece 𝒜 d) x n : J → A) =
      (DirectSum.decompose ℳ (Fintype.linearCombination A g x) n : M) :=
  homogeneousMap_decompose (shiftedFreePiece 𝒜 d) ℳ
    (Fintype.linearCombination A g).toAddMonoidHom
    (shiftedFreeGeneratingMap_homogeneous 𝒜 ℳ d g hg) n x

end VasiuICM
#print axioms VasiuICM.shiftedFreeGeneratingMap_decompose
