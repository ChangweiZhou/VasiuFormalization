import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! An actually surjective scalar functional with the same kernel identifies
an obstruction's actual range with the coefficient field. No finiteness or
rank premise is required. -/
noncomputable section
universe u v w
namespace VasiuICM
variable {R : Type u} [Field R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]

 def rangeEquivFieldOfSameKernel (δ : M →ₗ[R] N) (ρ : M →ₗ[R] R)
    (hρ : Function.Surjective ρ) (hker : ∀ x, δ x = 0 ↔ ρ x = 0) :
    δ.range ≃ₗ[R] R := by
  have hk : δ.ker = ρ.ker := by
    ext x
    exact hker x
  exact δ.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq δ.ker ρ.ker hk).trans (ρ.quotKerEquivOfSurjective hρ))

 theorem rangeEquivFieldOfSameKernel_apply (δ : M →ₗ[R] N) (ρ : M →ₗ[R] R)
    (hρ : Function.Surjective ρ) (hker : ∀ x, δ x = 0 ↔ ρ x = 0) (x : M) :
    rangeEquivFieldOfSameKernel δ ρ hρ hker ⟨δ x, ⟨x,rfl⟩⟩ = ρ x := by
  simp only [rangeEquivFieldOfSameKernel, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

 theorem finrank_range_eq_one_of_sameKernel (δ : M →ₗ[R] N) (ρ : M →ₗ[R] R)
    (hρ : Function.Surjective ρ) (hker : ∀ x, δ x = 0 ↔ ρ x = 0) :
    Module.finrank R δ.range = 1 := by
  rw [(rangeEquivFieldOfSameKernel δ ρ hρ hker).finrank_eq]
  exact Module.finrank_self R

end VasiuICM
#print axioms VasiuICM.rangeEquivFieldOfSameKernel
#print axioms VasiuICM.finrank_range_eq_one_of_sameKernel
