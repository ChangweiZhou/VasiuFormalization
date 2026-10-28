import RequestProject.Vasiu.ProjectiveIdealChartQuotientSections

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
variable {A : Type u} [CommRing A] {σ : Type*}
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  (I : (Proj 𝒜).IdealSheafData) {f g x : A} {d e : ℕ}
  (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e) (hx : x = f * g)

def projectiveIdealQuotientRestriction :
    (Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd) →+*
      (Away 𝒜 x ⧸ projectiveIdealChart 𝒜 I x
        (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)) :=
  Ideal.quotientMap _ (awayMap 𝒜 hg hx)
    (Ideal.map_le_iff_le_comap.mp (projectiveIdealChart_map_awayMap 𝒜 I hf hg hd he hx).le)

include he in
theorem projectiveIdealChartSectionMap_restrict (z : Away 𝒜 f) :
    projectiveIdealChartSectionMap 𝒜 I x
        (hx ▸ SetLike.mul_mem_graded hf hg) (by omega) (awayMap 𝒜 hg hx z) =
      (I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
        (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩))).op)
          (projectiveIdealChartSectionMap 𝒜 I f hf hd z) := by
  have hnat : CommRingCat.ofHom (awayMap 𝒜 hg hx) ≫
      Proj.awayToSection 𝒜 x ≫ I.subschemeι.app (Proj.basicOpen 𝒜 x) =
    Proj.awayToSection 𝒜 f ≫ I.subschemeι.app (Proj.basicOpen 𝒜 f) ≫
      I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
        (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩))).op := by
    rw [← Category.assoc,Proj.awayMap_awayToSection,Category.assoc]
    rw [I.subschemeι.naturality (homOfLE (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩)).op]
    have hm : (TopologicalSpace.Opens.map I.subschemeι.base).map
        (homOfLE (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩)) =
      homOfLE (I.subschemeι.preimage_mono (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩)) :=
      Subsingleton.elim _ _
    simp only [Quiver.Hom.unop_op,hm]
  have hr := congrArg CommRingCat.Hom.hom hnat
  simp only [CommRingCat.hom_comp,CommRingCat.ofHom_hom] at hr
  exact DFunLike.congr_fun hr z

/-- Every quotient comparison with its actual mk readback intertwines the
SAME quotient-localization map and the actual closed-subscheme restriction. -/
theorem projectiveIdealQuotientRestriction_sections
    (Ef : (Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd) ≃+*
      Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen 𝒜 f))
    (Ex : (Away 𝒜 x ⧸ projectiveIdealChart 𝒜 I x
        (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)) ≃+*
      Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen 𝒜 x))
    (hEf : ∀ z, Ef (Ideal.Quotient.mk _ z) = projectiveIdealChartSectionMap 𝒜 I f hf hd z)
    (hEx : ∀ z, Ex (Ideal.Quotient.mk _ z) = projectiveIdealChartSectionMap 𝒜 I x
      (hx ▸ SetLike.mul_mem_graded hf hg) (by omega) z)
    (z : Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd) :
    Ex (projectiveIdealQuotientRestriction 𝒜 I hf hg hd he hx z) =
      (I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
        (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩))).op) (Ef z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [projectiveIdealQuotientRestriction,Ideal.quotientMap_mk,hEx,hEf]
  exact projectiveIdealChartSectionMap_restrict 𝒜 I hf hg hd he hx a

end VasiuICM
#print axioms VasiuICM.projectiveIdealChartSectionMap_restrict
#print axioms VasiuICM.projectiveIdealQuotientRestriction_sections
