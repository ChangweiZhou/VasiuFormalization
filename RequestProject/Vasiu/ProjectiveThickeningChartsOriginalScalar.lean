import RequestProject.Vasiu.ProjectiveThickeningChartsOriginalSections

/-! Original structural R-scalars on the ACTUAL coefficient-thickening
chart, not scalar actions transported by a chosen ring equivalence. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem structuralAppLE_constants
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (f : Y ⟶ X)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    letI := p.sectionsAlgebra U
    letI := (f ≫ p).sectionsAlgebra V
    ∀ r : R, (f.appLE U V h).hom (algebraMap R Γ(X,U) r) =
      algebraMap R Γ(Y,V) r := by
  letI := p.sectionsAlgebra U
  letI := (f ≫ p).sectionsAlgebra V
  intro r
  have hc : ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ U (by simp)) ≫
      f.appLE U V h =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ p).appLE ⊤ V (by simp) := by
    rw [Category.assoc,Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom hc r

theorem exists_originalAffine_coefficientQuotient_sections_algEquiv
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (U : X.affineOpens) (I : Ideal R) :
    letI := p.sectionsAlgebra U.1
    let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ (O : (pullback p g).affineOpens)
      (hO : O.1 ≤ pullback.fst p g ⁻¹ᵁ U.1),
      O.1 = pullback.fst p g ⁻¹ᵁ U.1 ∧
      letI := (pullback.fst p g ≫ p).sectionsAlgebra O.1
      ∃ E : Γ(pullback p g,O.1) ≃ₐ[R]
          Γ(X,U.1) ⧸ I.map (algebraMap R Γ(X,U.1)),
        ∀ s : Γ(X,U.1), E ((pullback.fst p g).appLE U.1 O.1 hO s) =
          Ideal.Quotient.mk (I.map (algebraMap R Γ(X,U.1))) s := by
  letI := p.sectionsAlgebra U.1
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨O,hO,hOeq,E,hE⟩ := exists_originalAffine_coefficientQuotient_sections p U I
  letI := (pullback.fst p g ≫ p).sectionsAlgebra O.1
  have hs (r : R) := structuralAppLE_constants p (pullback.fst p g) U.1 O.1 hO r
  let Ealg : Γ(pullback p g,O.1) ≃ₐ[R]
      Γ(X,U.1) ⧸ I.map (algebraMap R Γ(X,U.1)) := by
    refine (AlgEquiv.ofCommutes (E) (?_))
    intro r
    rw [← hs r]
    exact hE (algebraMap R Γ(X,U.1) r)
  exact ⟨O,hO,hOeq,Ealg,hE⟩

end VasiuICM
#print axioms VasiuICM.structuralAppLE_constants
#print axioms VasiuICM.exists_originalAffine_coefficientQuotient_sections_algEquiv
