import RequestProject.Va3.ClopenInterSubscheme
import RequestProject.Conditional.Va3ClopenExtensionProperty

/-!
# An intersection of clopens of a model with the extension property has the extension property

The closed subscheme `inter W` cut out by a family of open and closed pieces `W i` of `M` (the
closed piece of Va3 6.2.3, which is closed but in general not open) inherits the EP from `M`:
extend to `M`, and the extension lands in every `W i` since the generic fibre of a test scheme is
dense and `W i` is closed; a morphism landing in every `W i` factors through `inter W`
(`ClopenInter.lift`). Only density of generic fibres of test schemes is used.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

variable {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {M : Scheme.{0}} {f : M ⟶ baseScheme O}

private theorem range_subset_of_denseRange' {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {g : A → B} {w : B → C} {s : Set C}
    (hg : DenseRange g) (hw : Continuous w) (hs : IsClosed s)
    (hgw : ∀ a, w (g a) ∈ s) : Set.range w ⊆ s := by
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ closure (Set.range g) := by rw [hg.closure_range]; trivial
  have hsub : Set.range g ⊆ w ⁻¹' s := by rintro _ ⟨a, rfl⟩; exact hgw a
  exact (hs.preimage hw).closure_subset_iff.mpr hsub hb

theorem HasExtensionProperty.of_clopenInter (h : HasExtensionProperty T f)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    {ι : Type*} (W : ι → M.Opens) (hW : ∀ i, IsClosed ((W i : M.Opens) : Set M)) :
    HasExtensionProperty T (ClopenInter.interι W ≫ f) := by
  intro Y fY hY u hu
  have hι : (ClopenInter.interι W) ≫ f = (ClopenInter.interι W) ≫ f := rfl
  let uM : genericFibre fY ⟶ genericFibre f := u ≫ genericFibreMap (ClopenInter.interι W) hι
  have huM : uM ≫ genericFibreStruct f = genericFibreStruct fY := by
    simp only [uM, Category.assoc, genericFibreMap_struct, hu]
  obtain ⟨⟨v, hv⟩, hvu, huniq⟩ := h fY hY uM huM
  have hvu' : genericFibreMap v hv = uM := hvu
  have hrange : ∀ i, Set.range v.base ⊆ (W i : Set M) := by
    intro i
    apply range_subset_of_denseRange' (genericDense fY hY) v.continuous (hW i)
    intro xi
    have : (genericFibreProj fY ≫ v).base xi =
        (u ≫ genericFibreProj ((ClopenInter.interι W) ≫ f) ≫ (ClopenInter.interι W)).base xi := by
      rw [← genericFibreMap_proj v hv, hvu']
      simp only [uM, Category.assoc, genericFibreMap_proj]
    change (genericFibreProj fY ≫ v).base xi ∈ (W i : Set M)
    rw [this, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact ClopenInter.range_interι_subset W i (hW i) ⟨_, rfl⟩
  let w := ClopenInter.lift W v hrange
  have hw : w ≫ (ClopenInter.interι W) = v := ClopenInter.lift_interι _ _ _
  have hwf : w ≫ (ClopenInter.interι W) ≫ f = fY := by rw [← Category.assoc, hw, hv]
  have hwu : genericFibreMap w hwf = u := by
    apply genericFibre_hom_ext
    · rw [← cancel_mono (ClopenInter.interι W), Category.assoc, ← Category.assoc (genericFibreMap w hwf),
        genericFibreMap_proj, Category.assoc, hw, ← genericFibreMap_proj v hv, hvu']
      simp only [uM, Category.assoc, genericFibreMap_proj]
    · rw [genericFibreMap_struct, hu]
  refine ⟨⟨w, hwf⟩, hwu, ?_⟩
  rintro ⟨w', hw'f⟩ hw'u
  have hw'f' : (w' ≫ (ClopenInter.interι W)) ≫ f = fY := by rw [Category.assoc]; exact hw'f
  have h1 : (⟨w' ≫ (ClopenInter.interι W), hw'f'⟩ : {v : Y ⟶ M // v ≫ f = fY}) = ⟨v, hv⟩ := by
    apply huniq
    change genericFibreMap (w' ≫ (ClopenInter.interι W)) hw'f' = uM
    rw [genericFibreMap_comp w' hw'f (ClopenInter.interι W) hι]
    simp only [uM]
    rw [← hw'u]
  apply Subtype.ext
  change w' = w
  rw [← cancel_mono (ClopenInter.interι W), hw]
  exact congrArg Subtype.val h1

end VasiuICM.ICMGeometry
