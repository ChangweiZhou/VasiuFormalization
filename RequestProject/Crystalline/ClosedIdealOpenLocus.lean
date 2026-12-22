import RequestProject.Reuse.AnthropicDrinfeldBasisRepresentation
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Identifying a closed representer with a constructed open locus

Equality of the all-test-scheme factorization criteria produces an isomorphism
over the ambient scheme. The resulting open-immersion conclusion applies to
the literal closed representer, not to a replacement object.
-/

noncomputable section
universe u
open CategoryTheory

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (J : S.IdealSheafData) (U : S.Opens)
    (h : ∀ {T : Scheme.{u}} (v : T ⟶ S),
      J.comap v = ⊥ ↔ Set.range v ⊆ (U : Set S))

include h

lemma exists_subschemeIsoOpen_of_comap_iff_range :
    ∃ e : J.subscheme ≅ U.toScheme, e.hom ≫ U.ι = J.subschemeι := by
  have hJ : J.comap J.subschemeι = ⊥ := by
    simpa using! AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot J (𝟙 _)
  let p : J.subscheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι J.subschemeι (by
    rw [Scheme.Opens.range_ι]
    exact (h J.subschemeι).mp hJ)
  have hp : p ≫ U.ι = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hU : J.comap U.ι = ⊥ := (h U.ι).mpr (by simp)
  obtain ⟨q, hq⟩ := AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J U.ι hU
  refine ⟨⟨p, q, ?_, ?_⟩, hp⟩
  · apply (cancel_mono J.subschemeι).mp
    simp only [Category.assoc, hq, hp, Category.id_comp]
  · apply (cancel_mono U.ι).mp
    simp only [Category.assoc, hp, hq, Category.id_comp]

/-- The canonical chosen isomorphism obtained from the two factorization criteria. -/
def subschemeIsoOpenOfComapIffRange : J.subscheme ≅ U.toScheme :=
  (exists_subschemeIsoOpen_of_comap_iff_range J U h).choose

@[reassoc (attr := simp)] lemma subschemeIsoOpenOfComapIffRange_hom_ι :
    (subschemeIsoOpenOfComapIffRange J U h).hom ≫ U.ι = J.subschemeι :=
  (exists_subschemeIsoOpen_of_comap_iff_range J U h).choose_spec

@[reassoc (attr := simp)] lemma subschemeIsoOpenOfComapIffRange_inv_ι :
    (subschemeIsoOpenOfComapIffRange J U h).inv ≫ J.subschemeι = U.ι := by
  rw [← subschemeIsoOpenOfComapIffRange_hom_ι J U h, Iso.inv_hom_id_assoc]

lemma isOpenImmersion_subschemeι_of_comap_iff_range : IsOpenImmersion J.subschemeι := by
  rw [← subschemeIsoOpenOfComapIffRange_hom_ι J U h]
  infer_instance

lemma etale_subschemeι_of_comap_iff_range : Etale J.subschemeι := by
  haveI := isOpenImmersion_subschemeι_of_comap_iff_range J U h
  infer_instance

end AlgebraicGeometry
