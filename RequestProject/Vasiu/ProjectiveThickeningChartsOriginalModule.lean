import RequestProject.Vasiu.ProjectiveThickeningChartsOriginalScalar
import RequestProject.Vasiu.ProjectiveThickeningChartsModuleQuotient

/-! Actual original affine-chart sections of a nonflat coefficient
thickening are the coefficient-adic MODULE quotient with the original R action.
No global H0 or formal-functions comparison is asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise
namespace VasiuICM

theorem exists_originalAffine_coefficientAdicModule_sections
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (U : X.affineOpens) (I : Ideal R) :
    letI := p.sectionsAlgebra U.1
    let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ (O : (pullback p g).affineOpens)
      (hO : O.1 ≤ pullback.fst p g ⁻¹ᵁ U.1),
      O.1 = pullback.fst p g ⁻¹ᵁ U.1 ∧
      letI := (pullback.fst p g ≫ p).sectionsAlgebra O.1
      ∃ E : (Γ(X,U.1) ⧸ (I • (⊤ : Submodule R Γ(X,U.1)))) ≃ₗ[R]
          Γ(pullback p g,O.1),
        ∀ s : Γ(X,U.1), E (Submodule.Quotient.mk s) =
          (pullback.fst p g).appLE U.1 O.1 hO s := by
  letI := p.sectionsAlgebra U.1
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨O,hO,hOeq,Ealg,hE⟩ :=
    exists_originalAffine_coefficientQuotient_sections_algEquiv p U I
  letI := (pullback.fst p g ≫ p).sectionsAlgebra O.1
  let E := (coefficientIdealModuleQuotientEquiv R Γ(X,U.1) I).trans Ealg.symm.toLinearEquiv
  refine ⟨O,hO,hOeq,E,?_⟩
  intro s
  apply Ealg.injective
  change Ealg (Ealg.symm (coefficientIdealModuleQuotientEquiv R Γ(X,U.1) I
    (Submodule.Quotient.mk s))) = _
  rw [AlgEquiv.apply_symm_apply,coefficientIdealModuleQuotientEquiv_mk]
  exact (hE s).symm

end VasiuICM
#print axioms VasiuICM.exists_originalAffine_coefficientAdicModule_sections
