import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Actual finite projectivity on affine target charts of a finite flat
morphism to a locally Noetherian scheme. No rank premise is imposed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem finiteFlat_affineChart_finite_projective
    {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ∧
      Module.Projective Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
  letI := (f.app U).hom.toAlgebra
  letI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  have hf : (f.app U).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]
    exact f.flat_appLE hU (hU.preimage f) le_rfl
  letI : Module.Flat Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := hf
  letI : Module.FinitePresentation Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    Module.finitePresentation_of_finite _ _
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

#print axioms finiteFlat_affineChart_finite_projective
end VasiuICM
