import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! A source localization cover proves open immersion only when pieces are
full inverse images of target opens. This supplies global injectivity rather
than incorrectly treating open immersion as source-local. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Honest source-local criterion with the full-preimage condition. Unlike
an arbitrary cover by local open immersions, these hypotheses force
injectivity of the SAME morphism. -/
theorem isOpenImmersion_of_preimage_cover
    {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (Z : ι → Scheme.{u}) (j : ∀ i, Z i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (V : ι → Y.Opens)
    (hcover : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (hpre : ∀ i, (j i).opensRange = f ⁻¹ᵁ V i)
    (hlocal : ∀ i, IsOpenImmersion (j i ≫ f)) : IsOpenImmersion f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨i,hxi⟩ := hcover x
    have hyi : y ∈ (j i).opensRange := by
      rw [hpre] at hxi ⊢
      change f y ∈ V i
      change f x ∈ V i at hxi
      rwa [← hxy]
    obtain ⟨z,hz⟩ := hxi
    obtain ⟨w,hw⟩ := hyi
    letI := hlocal i
    have hzw : z = w := (j i ≫ f).isOpenEmbedding.injective (by
      simpa only [Scheme.Hom.comp_apply,hz,hw] using! hxy)
    exact hz.symm.trans ((congrArg (j i) hzw).trans hw)
  apply IsOpenImmersion.of_forall_source_exists f hinj
  intro x
  obtain ⟨i,hxi⟩ := hcover x
  exact ⟨Z i,j i,inferInstance,hxi,hlocal i⟩

/-- The exact localized source-to-target composite is an open immersion
when its coefficient map is a localization at the target denominator. -/
theorem spec_localized_composite_isOpenImmersion
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) (b : B)
    (hlocal : letI := ((algebraMap C (Localization.Away (φ b))).comp φ).toAlgebra
      IsLocalization.Away b (Localization.Away (φ b))) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away (φ b)))) ≫
        Spec.map (CommRingCat.ofHom φ)) := by
  letI := ((algebraMap C (Localization.Away (φ b))).comp φ).toAlgebra
  letI := hlocal
  have h := IsOpenImmersion.of_isLocalization (R := B)
    (S := Localization.Away (φ b)) b
  simpa only [RingHom.algebraMap_toAlgebra,CommRingCat.ofHom_comp,Spec.map_comp] using! h

end VasiuICM
#print axioms VasiuICM.isOpenImmersion_of_preimage_cover
#print axioms VasiuICM.spec_localized_composite_isOpenImmersion
