import RequestProject.Reuse.AnthropicFiniteFlatContent

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Actual affine preimage sections of a finite flat LFP morphism, with the
literal structure-map algebra. No global extension or Noetherian premise. -/
theorem finiteFlat_affineSections_finite_projective
    {D T : Scheme.{u}} (g : D ⟶ T)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (U : T.affineOpens) :
    letI : Algebra Γ(T,U) Γ(D,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    Module.Finite Γ(T,U) Γ(D,g ⁻¹ᵁ U) ∧
    Module.FinitePresentation Γ(T,U) Γ(D,g ⁻¹ᵁ U) ∧
    Module.Projective Γ(T,U) Γ(D,g ⁻¹ᵁ U) := by
  letI : Algebra Γ(T,U) Γ(D,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  letI : Module.Finite Γ(T,U) Γ(D,g ⁻¹ᵁ U) := IsFinite.finite_app g U U.2
  letI : Module.Flat Γ(T,U) Γ(D,g ⁻¹ᵁ U) := by
    have := g.flat_appLE U.2 (U.2.preimage g) le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at this
  letI : Algebra.FinitePresentation Γ(T,U) Γ(D,g ⁻¹ᵁ U) := by
    have := g.finitePresentation_appLE U.2 (U.2.preimage g) le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at this
  letI : Module.FinitePresentation Γ(T,U) Γ(D,g ⁻¹ᵁ U) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  exact ⟨inferInstance,inferInstance,Module.Flat.projective_of_finitePresentation⟩

end VasiuICM
#print axioms VasiuICM.finiteFlat_affineSections_finite_projective
