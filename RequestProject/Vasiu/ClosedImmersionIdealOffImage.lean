import RequestProject.Reuse.AnthropicSectionCartier

/-! # The original closed-immersion ideal away from its image

An affine neighborhood disjoint from the actual image has empty inverse
image. The literal ideal there is therefore the full coordinate ring.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

theorem exists_affine_ker_eq_top_off_image
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (x : X) (hx : x ∉ Set.range f.base) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      (∀ y ∈ U.1, y ∉ Set.range f.base) ∧ f.ker.ideal U = ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUc⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (Set.range f.base)ᶜ from hx)
      f.isClosedEmbedding.isClosed_range.isOpen_compl
  have hbot : f ⁻¹ᵁ U = ⊥ :=
    eq_bot_iff.mpr fun y hy => hUc hy ⟨y, rfl⟩
  haveI := GraphLocalEquation.subsingleton_sections_bot Y hbot
  refine ⟨⟨U, hU⟩, hxU, fun y hy => hUc hy, ?_⟩
  rw [Scheme.Hom.ker_apply, eq_top_iff]
  exact fun a _ => RingHom.mem_ker.mpr (Subsingleton.elim _ _)

end VasiuICM

#print axioms VasiuICM.exists_affine_ker_eq_top_off_image
