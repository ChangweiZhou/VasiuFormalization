import RequestProject.Conditional.Va3InducedLevel
import RequestProject.Conditional.Va3RestrictFiniteEtale

/-!
# Transitions of the induced finite-level models (Va3 6.2.3, direction 1)

For `K₁ ≤ K₁'`, good levels `K₂'' ≤ K₂` of `K₁` and `K₁'`, and the transition `t : M/K₂'' → M/K₂`
of the model of `(G₂,X₂)`, a map `τ : U/K₁ → U/K₁'` compatible with the projections is the
restriction of `t` to the closed open pieces. So `τ` is finite étale when `t` is.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

theorem inducedLevel_transition_ι {K₁ K₁' : Subgroup Γ₁} {K₂'' K₂ : Subgroup Γ}
    (hg'' : IsGood ρ ϕ U hU K₁ K₂'') (hg : IsGood ρ ϕ U hU K₁' K₂)
    (hWc'' : IsClosed ((translates ρ U K₂'' : M.Opens) : Set M))
    (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q'' Q : Scheme.{u}} {π'' : M ⟶ Q''} {π : M ⟶ Q}
    (hπ'' : IsFiniteLevelQuotient ρ K₂'' π'') (hπ : IsFiniteLevelQuotient ρ K₂ π)
    (t : Q'' ⟶ Q) (ht : π'' ≫ t = π)
    (τ : (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').Q ⟶
      (inducedLevel ρ ϕ U hU K₁' K₂ hg hWc hπ).Q)
    (hτ : (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').proj ≫ τ =
      (inducedLevel ρ ϕ U hU K₁' K₂ hg hWc hπ).proj) :
    τ ≫ (inducedPiece ρ U K₂ hWc hπ).ι = (inducedPiece ρ U K₂'' hWc'' hπ'').ι ≫ t := by
  apply (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').isQuotient.hom_ext
  have h1 : (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').proj ≫ τ ≫
      (inducedPiece ρ U K₂ hWc hπ).ι = U.ι ≫ π := by
    erw [reassoc_of% hτ]; exact inducedLevel_proj_ι ρ ϕ U hU K₁' K₂ hg hWc hπ
  rw [h1]
  erw [inducedLevel_proj_ι_assoc ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'' t, ht]

theorem inducedLevel_transition_finite_etale {K₁ K₁' : Subgroup Γ₁} {K₂'' K₂ : Subgroup Γ}
    (hg'' : IsGood ρ ϕ U hU K₁ K₂'') (hg : IsGood ρ ϕ U hU K₁' K₂)
    (hWc'' : IsClosed ((translates ρ U K₂'' : M.Opens) : Set M))
    (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q'' Q : Scheme.{u}} {π'' : M ⟶ Q''} {π : M ⟶ Q}
    (hπ'' : IsFiniteLevelQuotient ρ K₂'' π'') (hπ : IsFiniteLevelQuotient ρ K₂ π)
    (t : Q'' ⟶ Q) [IsFinite t] [Etale t] (ht : π'' ≫ t = π)
    (τ : (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').Q ⟶
      (inducedLevel ρ ϕ U hU K₁' K₂ hg hWc hπ).Q)
    (hτ : (inducedLevel ρ ϕ U hU K₁ K₂'' hg'' hWc'' hπ'').proj ≫ τ =
      (inducedLevel ρ ϕ U hU K₁' K₂ hg hWc hπ).proj) :
    IsFinite τ ∧ Etale τ :=
  restrict_finite_etale t _ (isClosed_inducedPiece ρ U K₂'' hWc'' hπ'') _ τ
    (inducedLevel_transition_ι ρ ϕ U hU hg'' hg hWc'' hWc hπ'' hπ t ht τ hτ)

end VasiuICM.FiniteLevel.InducedQuotient
