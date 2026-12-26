import RequestProject.Conditional.Va3Remark3215FromExtensionProperty

/-!
# A clopen piece of a model with the extension property has the extension property

Used in Va3, Lemma 6.2.3 (`Va2.tex` l. 4710: "Obviously `Sh_p(G₁,X₁,H₁)` has the EP"): the Zariski
closure of an open closed generic piece is an open closed piece of the ambient model, and it
inherits the EP. The only input beyond the EP of the ambient model is density of generic fibres
of the test schemes.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

variable {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {M : Scheme.{0}} {f : M ⟶ baseScheme O}

private theorem range_subset_of_denseRange {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {g : A → B} {w : B → C} {s : Set C}
    (hg : DenseRange g) (hw : Continuous w) (hs : IsClosed s)
    (hgw : ∀ a, w (g a) ∈ s) : Set.range w ⊆ s := by
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ closure (Set.range g) := by rw [hg.closure_range]; trivial
  have hsub : Set.range g ⊆ w ⁻¹' s := by rintro _ ⟨a, rfl⟩; exact hgw a
  exact (hs.preimage hw).closure_subset_iff.mpr hsub hb

theorem HasExtensionProperty.of_isClosed_opens (h : HasExtensionProperty T f)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (U : M.Opens) (hU : IsClosed (U : Set M)) :
    HasExtensionProperty T (U.ι ≫ f) := by
  intro Y fY hY u hu
  have hι : U.ι ≫ f = U.ι ≫ f := rfl
  let uM : genericFibre fY ⟶ genericFibre f := u ≫ genericFibreMap U.ι hι
  have huM : uM ≫ genericFibreStruct f = genericFibreStruct fY := by
    simp only [uM, Category.assoc, genericFibreMap_struct, hu]
  obtain ⟨⟨v, hv⟩, hvu, huniq⟩ := h fY hY uM huM
  have hvu' : genericFibreMap v hv = uM := hvu
  have hrange : Set.range v.base ⊆ Set.range U.ι.base := by
    rw [U.range_ι]
    apply range_subset_of_denseRange (genericDense fY hY) v.continuous hU
    intro xi
    have : (genericFibreProj fY ≫ v).base xi =
        (u ≫ genericFibreProj (U.ι ≫ f) ≫ U.ι).base xi := by
      rw [← genericFibreMap_proj v hv, hvu']
      simp only [uM, Category.assoc, genericFibreMap_proj]
    change (genericFibreProj fY ≫ v).base xi ∈ (U : Set M)
    rw [this, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    rw [← U.range_ι]
    exact ⟨_, rfl⟩
  let w := IsOpenImmersion.lift U.ι v hrange
  have hw : w ≫ U.ι = v := IsOpenImmersion.lift_fac _ _ _
  have hwf : w ≫ U.ι ≫ f = fY := by rw [← Category.assoc, hw, hv]
  have hwu : genericFibreMap w hwf = u := by
    apply genericFibre_hom_ext
    · rw [← cancel_mono U.ι, Category.assoc, ← Category.assoc (genericFibreMap w hwf),
        genericFibreMap_proj, Category.assoc, hw, ← genericFibreMap_proj v hv, hvu']
      simp only [uM, Category.assoc, genericFibreMap_proj]
    · rw [genericFibreMap_struct, hu]
  refine ⟨⟨w, hwf⟩, hwu, ?_⟩
  rintro ⟨w', hw'f⟩ hw'u
  have hw'f' : (w' ≫ U.ι) ≫ f = fY := by rw [Category.assoc]; exact hw'f
  have h1 : (⟨w' ≫ U.ι, hw'f'⟩ : {v : Y ⟶ M // v ≫ f = fY}) = ⟨v, hv⟩ := by
    apply huniq
    change genericFibreMap (w' ≫ U.ι) hw'f' = uM
    rw [genericFibreMap_comp w' hw'f U.ι hι]
    simp only [uM]
    rw [← hw'u]
  apply Subtype.ext
  change w' = w
  rw [← cancel_mono U.ι, hw]
  exact congrArg Subtype.val h1

end VasiuICM.ICMGeometry

#print axioms VasiuICM.ICMGeometry.HasExtensionProperty.of_isClosed_opens
