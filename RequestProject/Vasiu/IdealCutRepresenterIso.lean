import RequestProject.Vasiu.TwoSectionEqualityClosedCut

/-! Identify a scheme representing the SAME ideal-cut factorization functor
with that actual closed subscheme. The result preserves its map to the base. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.SectionEqualityCut
variable {T D : Scheme.{u}} (J : T.IdealSheafData) (k : D ⟶ T)
  (h : ∀ (Z : Scheme.{u}) (v : Z ⟶ T),
    J.comap v = ⊥ ↔ ∃! l : Z ⟶ D, l ≫ k = v)

variable (hk : J.comap k = ⊥)

private def cutToRepresenter : J.subscheme ⟶ D :=
  Classical.choose ((h J.subscheme J.subschemeι).mp (by
    simpa only [Category.id_comp] using!
      AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot J (𝟙 _)))

private theorem cutToRepresenter_spec :
    cutToRepresenter J k h ≫ k = J.subschemeι :=
  (Classical.choose_spec ((h J.subscheme J.subschemeι).mp (by
    simpa only [Category.id_comp] using!
      AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot J (𝟙 _)))).1

private def representerToCut : D ⟶ J.subscheme :=
  Classical.choose (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J k hk)

private theorem representerToCut_spec :
    representerToCut J k hk ≫ J.subschemeι = k :=
  Classical.choose_spec (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J k hk)

def idealCutRepresenterIso : D ≅ J.subscheme where
  hom := representerToCut J k hk
  inv := cutToRepresenter J k h
  hom_inv_id := by
    obtain ⟨q,hq,hu⟩ := (h D k).mp hk
    apply (hu _ ?_).trans (hu (𝟙 D) (Category.id_comp k)).symm
    rw [Category.assoc, cutToRepresenter_spec, representerToCut_spec]
  inv_hom_id := by
    apply (cancel_mono J.subschemeι).mp
    simp only [Category.assoc, representerToCut_spec, cutToRepresenter_spec,
      Category.id_comp]

@[reassoc] theorem idealCutRepresenterIso_hom_inclusion :
    (idealCutRepresenterIso J k h hk).hom ≫ J.subschemeι = k :=
  representerToCut_spec J k hk

include h hk in
theorem idealCutRepresenter_isOpenImmersion [IsOpenImmersion J.subschemeι] :
    IsOpenImmersion k := by
  rw [← idealCutRepresenterIso_hom_inclusion J k h hk]
  infer_instance

end VasiuICM.SectionEqualityCut
#print axioms VasiuICM.SectionEqualityCut.idealCutRepresenterIso
#print axioms VasiuICM.SectionEqualityCut.idealCutRepresenter_isOpenImmersion
