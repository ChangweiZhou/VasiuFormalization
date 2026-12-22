import RequestProject.Vasiu.FiniteShiftedFreeDecomposition

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [Ring A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
variable {J : Type w} (d : J → ℤ)

/-- Actual scalar multiplication preserves the shifted free grading.
This enables the next syzygy step in the same finite shifted free module. -/
instance shiftedFreePiece_gradedSMul : SetLike.GradedSMul 𝒜 (shiftedFreePiece 𝒜 d) where
  smul_mem {i j} {a x} ha hx := by
    intro k
    change a * x k ∈ 𝒜 ((i+j)-d k)
    simpa only [sub_eq_add_neg,add_assoc] using!
      (SetLike.GradedMul.mul_mem ha (hx k))

end VasiuICM
#print axioms VasiuICM.shiftedFreePiece_gradedSMul
