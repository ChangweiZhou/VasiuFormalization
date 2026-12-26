import RequestProject.Va3.GeometricLevelQuotient
import RequestProject.Conditional.Va3InducedLevel

/-!
# `IsGood` from geometric quotients (Va3 3.2.15 / 6.2.3, direction 1)

A level `K₂ ⊇ ϕ(K₁)` is good for `K₁` as soon as, at every smaller level `K₂' ⊇ ϕ(K₁)`, the
morphism from `U` onto its image in `M/K₂'` is a geometric quotient by the profinite group `K₁`
(`GeometricLevelQuotient.IsGeometric`): affine, universally closed, surjective, injective on affine
sections, with open stabilisers of sections and `K₁`-invariant sections pulled back from the image.

This replaces the stabiliser condition `IsStabilizerGood`, which is false in general for a
disconnected `U`, by conditions on `U → V` alone: no element of `K₂'` needs to act on all of `U`
like an element of `ϕ(K₁)`, and no condition on translates of `U` is needed.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

/-- **`IsGood` from geometric quotients.** -/
theorem isGood_of_isGeometric (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) [TopologicalSpace K₁]
    [CompactSpace K₁] [TotallyDisconnectedSpace K₁] [IsTopologicalGroup K₁]
    (hK : K₁.map ϕ ≤ K₂)
    (hgeom : ∀ K₂' : Subgroup Γ, K₂' ≤ K₂ → K₁.map ϕ ≤ K₂' →
      ∀ (hWc : IsClosed ((translates ρ U K₂' : M.Opens) : Set M)) {Q : Scheme.{u}} {π : M ⟶ Q}
        (hπ : IsFiniteLevelQuotient ρ K₂' π),
        GeometricLevelQuotient.IsGeometric (restrictActionVia ρ ϕ U hU) K₁
          (iU U (translates ρ U K₂') (le_translates ρ U K₂') ≫
            p ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ)) :
    IsGood ρ ϕ U hU K₁ K₂ :=
  ⟨hK, fun K₂' hle hK' hWc _ _ hπ => (hgeom K₂' hle hK' hWc hπ).isFiniteLevelQuotient⟩

end VasiuICM.FiniteLevel.InducedQuotient
