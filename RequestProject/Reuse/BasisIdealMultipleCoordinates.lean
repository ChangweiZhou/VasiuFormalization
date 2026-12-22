import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
  (ι : Type*) [Fintype ι] (b : Module.Basis ι A M) (I : Ideal A)

theorem basis_mem_ideal_smul_top_iff (v : M) :
    v ∈ I • (⊤ : Submodule A M) ↔ ∀ i, b.repr v i ∈ I := by
  classical
  constructor
  · intro hv i
    have hle : I • (⊤ : Submodule A M) ≤ I.comap (b.coord i) := by
      apply Submodule.smul_le.mpr
      intro a ha w hw
      change b.repr (a • w) i ∈ I
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm] using! I.smul_mem (b.repr w i) ha
    exact hle hv
  · intro hv
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem_smul (hv i) (by trivial)

end VasiuICM
