import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite homogeneous generators for actual homogeneous submodules.
This supplies one finite syzygy step, not a finite global projective dimension. -/
noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [Semiring A]
variable {M : Type v} [AddCommMonoid M] [Module A M]
variable {ι : Type w} [DecidableEq ι]
variable {σ : Type*} [SetLike σ M] [AddSubmonoidClass σ M]
variable (ℳ : ι → σ) [DirectSum.Decomposition ℳ]

/-- An FG homogeneous submodule admits an actual finite homogeneous spanning set. -/
theorem homogeneousSubmodule_exists_finset_generators
    (P : Submodule A M) (hP : P.IsHomogeneous ℳ) (hfg : P.FG) :
    ∃ s : Finset M, Submodule.span A (s : Set M) = P ∧
      ∀ x ∈ s, ∃ i : ι, x ∈ ℳ i := by
  classical
  let H : Set M := {x | x ∈ P ∧ ∃ i : ι, x ∈ ℳ i}
  have hspan : Submodule.span A H = P := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun x hx => hx.1)
    · intro x hx
      rw [← DirectSum.sum_support_decompose ℳ x]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.subset_span
      exact ⟨hP i hx, i, (DirectSum.decompose ℳ x i).property⟩
  have hfg' : (Submodule.span A H).FG := hspan.symm ▸ hfg
  obtain ⟨s,hs,hss⟩ := (Submodule.fg_span_iff_fg_span_finset_subset H).mp hfg'
  refine ⟨s,hss.symm.trans hspan,?_⟩
  intro x hx
  exact (hs hx).2

end VasiuICM
#print axioms VasiuICM.homogeneousSubmodule_exists_finset_generators
