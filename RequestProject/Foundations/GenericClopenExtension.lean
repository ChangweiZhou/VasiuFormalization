import RequestProject.Foundations.GenericClopenGrouping

/-!
# Extending an open and closed piece of a dense open part

`Y` locally noetherian with domain stalks (for instance normal), `q : G ⟶ Y` an open immersion with
dense image (the generic fibre of a flat scheme over a discrete valuation ring). Every open and
closed subset `Z` of `G` is `q⁻¹ V` for an open and closed `V ⊆ Y`: the union of the irreducible
components of `Y` whose generic part lies in `Z`.
-/

namespace VasiuICM.Foundations

open AlgebraicGeometry

variable {Y G : Scheme.{0}} [IsLocallyNoetherian Y]

/-- **A clopen piece of a dense open part extends to a clopen piece.** -/
theorem exists_isClopen_preimage_eq (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (q : G ⟶ Y) [IsOpenImmersion q] (hq : DenseRange q.base) (Z : Set G) (hZ : IsClopen Z) :
    ∃ V : Set Y, IsClopen V ∧ q.base ⁻¹' V = Z := by
  have hdich : ∀ y : Y, componentPreimage q y ⊆ Z ∨ componentPreimage q y ⊆ Zᶜ := by
    intro y
    have hP := componentPreimage_isPreconnected hY q inferInstance y
    by_cases h : (componentPreimage q y ∩ Z).Nonempty
    · exact Or.inl (hP.subset_isClopen hZ h)
    · refine Or.inr fun g hg hgZ => h ⟨g, hg, hgZ⟩
  have hconst : ∀ {y z : Y}, z ∈ irreducibleComponent y →
      componentPreimage q z = componentPreimage q y := by
    intro y z hz
    have hcomp : irreducibleComponent z = irreducibleComponent y :=
      (eq_irreducibleComponent_of_mem hY (irreducibleComponent_mem_irreducibleComponents y) hz).symm
    simp [componentPreimage, hcomp]
  refine ⟨{y | componentPreimage q y ⊆ Z}, ⟨?_, ?_⟩, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, fun z hz => ?_, isOpen_irreducibleComponent hY y,
      mem_irreducibleComponent⟩
    show ¬ componentPreimage q z ⊆ Z
    rw [hconst hz]; exact hy
  · rw [isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, fun z hz => ?_, isOpen_irreducibleComponent hY y,
      mem_irreducibleComponent⟩
    show componentPreimage q z ⊆ Z
    rw [hconst hz]; exact hy
  · ext g
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro h
      exact h (show g ∈ componentPreimage q (q.base g) from mem_irreducibleComponent)
    · intro hg
      rcases hdich (q.base g) with h | h
      · exact h
      · exact absurd hg (h (show g ∈ componentPreimage q (q.base g) from mem_irreducibleComponent))

end VasiuICM.Foundations
