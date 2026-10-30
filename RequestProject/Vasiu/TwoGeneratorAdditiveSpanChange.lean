import Mathlib.Algebra.Group.Subgroup.Basic

/-! Adding an integral multiple of the first generator to the second
preserves the actual generated additive subgroup. -/
namespace VasiuICM
variable {A : Type*} [AddCommGroup A]

theorem twoGeneratorAdditiveSpan_eq_of_shift (u v w : A) (k : ℤ)
    (hw : w = v + k • u) :
    AddSubgroup.closure ({u,v} : Set A) = AddSubgroup.closure ({u,w} : Set A) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      exact AddSubgroup.subset_closure (by simp)
    · subst x
      have hu : u ∈ AddSubgroup.closure ({u,w} : Set A) := AddSubgroup.subset_closure (by simp)
      have hw' : w ∈ AddSubgroup.closure ({u,w} : Set A) := AddSubgroup.subset_closure (by simp)
      have hv : v = w - k • u := by rw [hw,add_sub_cancel_right]
      rw [hv]
      exact (AddSubgroup.closure ({u,w} : Set A)).sub_mem hw'
        ((AddSubgroup.closure ({u,w} : Set A)).zsmul_mem hu k)
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      exact AddSubgroup.subset_closure (by simp)
    · subst x
      have hu : u ∈ AddSubgroup.closure ({u,v} : Set A) := AddSubgroup.subset_closure (by simp)
      have hv : v ∈ AddSubgroup.closure ({u,v} : Set A) := AddSubgroup.subset_closure (by simp)
      rw [hw]
      exact (AddSubgroup.closure ({u,v} : Set A)).add_mem hv
        ((AddSubgroup.closure ({u,v} : Set A)).zsmul_mem hu k)

end VasiuICM
#print axioms VasiuICM.twoGeneratorAdditiveSpan_eq_of_shift
