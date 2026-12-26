import Mathlib.Topology.NoetherianSpace

/-!
# Decreasing families of closed sets in a Noetherian space stabilize

Step (2) of Deligne's proof of [De1, 1.15], used for Va3 3.2.14: the graphs of the equivalence
relations induced by smaller and smaller levels form a decreasing family of closed subsets of a
Noetherian space, indexed by a codirected set; such a family attains its infimum.
-/

namespace TopologicalSpace

variable {α : Type*} [TopologicalSpace α] [NoetherianSpace α] {ι : Type*} [Preorder ι]

/-- A monotone family of closed subsets of a Noetherian space indexed by a nonempty codirected
preorder (`i ≤ j → F i ≤ F j`) has a member contained in every member. -/
theorem NoetherianSpace.exists_le_of_monotone_closeds [Nonempty ι]
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (F : ι → Closeds α) (hF : Monotone F) :
    ∃ i₀, ∀ i, F i₀ ≤ F i := by
  obtain ⟨_, ⟨i₀, rfl⟩, hmin⟩ := (wellFounded_lt (α := Closeds α)).has_min (Set.range F)
    ⟨_, Classical.arbitrary ι, rfl⟩
  refine ⟨i₀, fun i => ?_⟩
  obtain ⟨k, hki₀, hki⟩ := hdir i₀ i
  have hk : F k ≤ F i₀ := hF hki₀
  have heq : F k = F i₀ := by
    by_contra hne
    exact hmin (F k) ⟨k, rfl⟩ (lt_of_le_of_ne hk hne)
  exact heq ▸ hF hki

/-- Same, as the equality of the minimal member with the infimum. -/
theorem NoetherianSpace.exists_eq_iInf_of_monotone_closeds [Nonempty ι]
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (F : ι → Closeds α) (hF : Monotone F) :
    ∃ i₀, F i₀ = ⨅ i, F i := by
  obtain ⟨i₀, h⟩ := NoetherianSpace.exists_le_of_monotone_closeds hdir F hF
  exact ⟨i₀, le_antisymm (le_iInf h) (iInf_le _ _)⟩

end TopologicalSpace
