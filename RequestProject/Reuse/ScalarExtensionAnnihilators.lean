import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

theorem scalarExtension_smul_tmul (r : R) (b : B) (m : M) :
    algebraMap R B r • (b ⊗ₜ[R] m) = b ⊗ₜ[R] (r • m) := by
  simpa only [Algebra.smul_def, smul_tmul', smul_eq_mul] using!
    (TensorProduct.smul_tmul r b m)

/-- A common annihilator extends to the canonical target-ring tensor action. -/
theorem scalarExtension_annihilator (r : R) (h : ∀ m : M, r • m = 0) :
    ∀ z : B ⊗[R] M, algebraMap R B r • z = 0 := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul b m => rw [scalarExtension_smul_tmul, h m, tmul_zero]
  | add z w hz hw => rw [smul_add, hz, hw, zero_add]

/-- An annihilator of the cokernel remains one after scalar extension; no flatness. -/
theorem scalarExtension_cokernel_annihilator (r : R) (φ : M →ₗ[R] N)
    (h : ∀ n : N, r • n ∈ LinearMap.range φ) :
    ∀ z : B ⊗[R] N, algebraMap R B r • z ∈ LinearMap.range (φ.baseChange B) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simpa only [smul_zero] using! (LinearMap.range (φ.baseChange B)).zero_mem
  | tmul b n =>
    obtain ⟨m, hm⟩ := h n
    refine ⟨b ⊗ₜ[R] m, ?_⟩
    rw [LinearMap.baseChange_tmul, hm, scalarExtension_smul_tmul]
  | add z w hz hw =>
    rw [smul_add]
    exact (LinearMap.range (φ.baseChange B)).add_mem hz hw
end VasiuICM
#print axioms VasiuICM.scalarExtension_smul_tmul
#print axioms VasiuICM.scalarExtension_annihilator
#print axioms VasiuICM.scalarExtension_cokernel_annihilator
