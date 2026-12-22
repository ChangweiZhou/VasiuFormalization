import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {M : Type u} [AddCommMonoid M] {N : Type v} [AddCommMonoid N]
variable {ι : Type w} [DecidableEq ι]
variable {σ : Type*} [SetLike σ M] [AddSubmonoidClass σ M]
variable {τ : Type*} [SetLike τ N] [AddSubmonoidClass τ N]
variable (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
variable (𝒩 : ι → τ) [DirectSum.Decomposition 𝒩]

/-- A homogeneous additive map commutes with the actual native decompositions. -/
theorem homogeneousMap_decompose (f : M →+ N)
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i) (n : ι) (x : M) :
    f (DirectSum.decompose ℳ x n : M) =
      (DirectSum.decompose 𝒩 (f x) n : N) := by
  classical
  have H : ∀ z : ⨁ i, ℳ i,
      f (z n : M) = (DirectSum.decompose 𝒩 (f ((DirectSum.decompose ℳ).symm z)) n : N) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      by_cases hi : i = n
      · subst i
        simp only [DirectSum.of_eq_same,DirectSum.decompose_symm_of]
        exact (DirectSum.decompose_of_mem_same 𝒩 (hf n y y.property)).symm
      · simp only [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),ZeroMemClass.coe_zero,
          map_zero,DirectSum.decompose_symm_of,
          DirectSum.decompose_of_mem_ne 𝒩 (hf i y y.property) hi]
    | add z w hz hw =>
      simpa only [DirectSum.add_apply,AddMemClass.coe_add,
        DirectSum.decompose_symm_add,map_add,DirectSum.decompose_add] using congrArg₂ (· + ·) hz hw
  simpa only [Equiv.symm_apply_apply] using! H (DirectSum.decompose ℳ x)

end VasiuICM
#print axioms VasiuICM.homogeneousMap_decompose
