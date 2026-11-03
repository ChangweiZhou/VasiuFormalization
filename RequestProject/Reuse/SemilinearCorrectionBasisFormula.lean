import RequestProject.Reuse.SemilinearLinearizationCorrection

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι A M)
  (Ψ : M →ₛₗ[σ] M) (hΨ : Submodule.span A (Set.range Ψ) = ⊤)
  (U : M ≃ₗ[A] M) (hU : ∀ i, Ψ (b i) = U (b i))

include hU in
/-- Read back the existing linearization correction through an ordinary basis expansion.
No tensor carrier, scalar action or inverse linearization is unfolded. -/
theorem semilinearLinearizationCorrection_basis_formula (η : M →ₛₗ[σ] N) (j : ι) :
    semilinearLinearizationCorrection A σ M N b Ψ hΨ η (b j) =
      ∑ c, b.repr (U.symm (b j)) c • η (b c) := by
  have hsum := congrArg U (b.sum_repr (U.symm (b j)))
  simp only [map_sum, map_smul, U.apply_symm_apply] at hsum
  calc
    semilinearLinearizationCorrection A σ M N b Ψ hΨ η (b j) =
        semilinearLinearizationCorrection A σ M N b Ψ hΨ η
          (∑ c, b.repr (U.symm (b j)) c • U (b c)) :=
      congrArg (semilinearLinearizationCorrection A σ M N b Ψ hΨ η) hsum.symm
    _ = ∑ c, b.repr (U.symm (b j)) c • η (b c) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [map_smul, ← hU c, semilinearLinearizationCorrection_apply]

end VasiuICM
