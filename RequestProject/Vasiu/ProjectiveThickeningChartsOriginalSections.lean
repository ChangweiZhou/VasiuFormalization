import RequestProject.Vasiu.ProjectiveThickeningChartsOriginalOpen
import RequestProject.Vasiu.OpenTensorChartParameterReadback

/-! Literal sections of the ACTUAL pulled-back affine open are the quotient
of the original affine section ring by the extended coefficient ideal.
The projection on sections is precisely the quotient map; no flatness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem exists_originalAffine_coefficientQuotient_sections
    (p : X ⟶ Spec (.of R)) (U : X.affineOpens) (I : Ideal R) :
    letI := p.sectionsAlgebra U.1
    let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ (O : (pullback p g).affineOpens)
      (hO : O.1 ≤ pullback.fst p g ⁻¹ᵁ U.1),
      O.1 = pullback.fst p g ⁻¹ᵁ U.1 ∧
      ∃ E : Γ(pullback p g,O.1) ≃+*
          Γ(X,U.1) ⧸ I.map (algebraMap R Γ(X,U.1)),
        ∀ s : Γ(X,U.1), E ((pullback.fst p g).appLE U.1 O.1 hO s) =
          Ideal.Quotient.mk (I.map (algebraMap R Γ(X,U.1))) s := by
  letI := p.sectionsAlgebra U.1
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let Q := Γ(X,U.1) ⧸ I.map (algebraMap R Γ(X,U.1))
  obtain ⟨k,hk,hfst,hrange⟩ := exists_originalAffine_coefficientQuotient_chart p U I
  letI := hk
  let O : (pullback p g).affineOpens :=
    ⟨k ''ᵁ ⊤,(isAffineOpen_top (Spec (.of Q))).image_of_isOpenImmersion k⟩
  have hOeq : O.1 = pullback.fst p g ⁻¹ᵁ U.1 :=
    (Scheme.Hom.image_top_eq_opensRange k).trans hrange
  let E : Γ(pullback p g,O.1) ≃+* Q :=
    ((k.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of Q)).commRingCatIsoToRingEquiv
  refine ⟨O,hOeq.le,hOeq,E,?_⟩
  intro s
  exact openTensorChart_parameter_readback (pullback.fst p g) k U
    (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R Γ(X,U.1)))))
    hOeq.le hfst s

end VasiuICM
#print axioms VasiuICM.exists_originalAffine_coefficientQuotient_sections
