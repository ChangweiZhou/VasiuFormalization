import RequestProject.Vasiu.ProjectiveThickeningChartsOriginalModule
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise
namespace VasiuICM

def coefficientAdicQuotientCongr {R M L : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup L] [Module R M] [Module R L]
    (I : Ideal R) (e : M ≃ₗ[R] L) :
    (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R]
      (L ⧸ (I • (⊤ : Submodule R L))) :=
  Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_smul'', Submodule.map_top]
    rw [LinearMap.range_eq_top.mpr e.surjective])

@[simp] theorem coefficientAdicQuotientCongr_mk {R M L : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup L] [Module R M] [Module R L]
    (I : Ideal R) (e : M ≃ₗ[R] L) (x : M) :
    coefficientAdicQuotientCongr I e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e x) := rfl

/-- Canonical preimage-open version: no arbitrary chart or scalar action is chosen. -/
theorem exists_originalAffine_coefficientAdicModule_canonical_sections
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (U : X.affineOpens) (I : Ideal R) :
    letI := p.sectionsAlgebra U.1
    let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let V := pullback.fst p g ⁻¹ᵁ U.1
    letI := (pullback.fst p g ≫ p).sectionsAlgebra V
    ∃ E : (Γ(X,U.1) ⧸ (I • (⊤ : Submodule R Γ(X,U.1)))) ≃ₗ[R]
        Γ(pullback p g,V),
      ∀ s : Γ(X,U.1), E (Submodule.Quotient.mk s) =
        (pullback.fst p g).app U.1 s := by
  letI := p.sectionsAlgebra U.1
  obtain ⟨⟨O,hOaff⟩,hO,hOeq,E,hE⟩ :=
    exists_originalAffine_coefficientAdicModule_sections p U I
  dsimp only at hOeq
  subst O
  refine ⟨E,?_⟩
  intro s
  simpa only [Scheme.Hom.appLE_eq_app] using! hE s

end VasiuICM
#print axioms VasiuICM.coefficientAdicQuotientCongr
#print axioms VasiuICM.exists_originalAffine_coefficientAdicModule_canonical_sections
