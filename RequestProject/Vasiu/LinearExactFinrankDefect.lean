import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The dimension defect of an actual four-term exact section sequence -/

noncomputable section
open Module

namespace LinearMap

variable {K M N P : Type*} [Field K] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [Module K M] [Module K N] [Module K P]
  [Module.Finite K M] [Module.Finite K N]

/-- The obstruction image measures the dimension defect, without a rank assumption on P. -/
theorem finrank_defect_of_exact (f : K →ₗ[K] M) (g : M →ₗ[K] N) (d : N →ₗ[K] P)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgd : g.range = d.ker) :
    finrank K M + finrank K d.range = finrank K N + 1 := by
  have hconst : finrank K f.range = 1 := by
    rw [← (LinearEquiv.ofInjective f hf).finrank_eq, finrank_self]
  have hg := g.finrank_range_add_finrank_ker
  have hd := d.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hfg, hconst, hgd] at hg
  omega

end LinearMap

#print axioms LinearMap.finrank_defect_of_exact
