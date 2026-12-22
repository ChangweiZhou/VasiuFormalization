import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Clopen

/-! Clopen lifting is invariant under changing the embedding to another
embedding with the SAME actual range. This is purely a change of fibre model,
not an existence theorem for clopen lifts. -/
noncomputable section
universe u v w
namespace VasiuICM
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (f : Y → X) (g : Z → X)
  (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
  (hr : Set.range f = Set.range g)

def embeddingSameRangeHomeomorph : Y ≃ₜ Z :=
  hf.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hg.toHomeomorph.symm)

theorem embeddingSameRangeHomeomorph_over (y : Y) :
    g (embeddingSameRangeHomeomorph f g hf hg hr y) = f y := by
  have h := hg.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr hr) (hf.toHomeomorph y))
  have hv := congrArg Subtype.val h
  simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe] using! hv

/- Transport the literal preimage lifting property along the uniquely
induced homeomorphism over the common ambient space. -/
include hf hg hr in
theorem clopenEffectivity_of_embeddings_sameRange
    (heff : ∀ W : Set Y, IsClopen W →
      ∃ U : Set X, IsClopen U ∧ f ⁻¹' U = W) :
    ∀ W : Set Z, IsClopen W →
      ∃ U : Set X, IsClopen U ∧ g ⁻¹' U = W := by
  intro W hW
  let e := embeddingSameRangeHomeomorph f g hf hg hr
  obtain ⟨U, hU, htrace⟩ := heff (e ⁻¹' W) (hW.preimage e.continuous)
  refine ⟨U, hU, ?_⟩
  ext z
  have he : f (e.symm z) = g z := by
    have h := embeddingSameRangeHomeomorph_over f g hf hg hr (e.symm z)
    change g (e (e.symm z)) = f (e.symm z) at h
    simpa only [e.apply_symm_apply] using! h.symm
  have hm := Set.ext_iff.mp htrace (e.symm z)
  change f (e.symm z) ∈ U ↔ e (e.symm z) ∈ W at hm
  change g z ∈ U ↔ z ∈ W
  simpa only [he, e.apply_symm_apply] using! hm

end VasiuICM
#print axioms VasiuICM.embeddingSameRangeHomeomorph_over
#print axioms VasiuICM.clopenEffectivity_of_embeddings_sameRange
