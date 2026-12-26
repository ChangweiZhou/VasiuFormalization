import RequestProject.Va3.IsGoodFullModel
import RequestProject.Va3.InvariantQuotientScheme
import RequestProject.Va3.FiniteOrbits

/-!
# Goodness gives the quotient on sections

If the level `K₂` is good for `K₁` (`U → V ⊆ M/K₂` is a categorical `K₁`-quotient), then over every
affine open `W` of the image piece `V` the `K₁`-invariant sections of `U` over its preimage come from
`W`. This is the converse of `isGood_of_level_sections`, through the scheme of invariants
(`InvariantQuotientScheme.exists_app_of_isQuotient`), with the finiteness of orbits from the open
stabilisers (`SectionContinuity.qU_isOpen_stab`). It supplies the quotient-on-sections input of the
generic-fibre data wherever goodness is known, for instance for `ϕ = id`.
-/

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Γ₁ : Type}
  [Group Γ₁] {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
  (K₁ : Subgroup Γ₁) [TopologicalSpace K₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [TotallyDisconnectedSpace K₁]
  (K₂ : CompactOpenSubgroup Γ) (hK : K₁.map ϕ ≤ K₂.toSubgroup)
  (hWc₂ : IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))

/-- **Invariant sections of `U` come from the image piece, when `K₂` is good for `K₁`.** -/
theorem qU_exists_app_of_isGood (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (D.transition h))
    (hϕc : Continuous (fun k : K₁ => ϕ k)) (hgood : IsGood ρ ϕ U hU K₁ K₂.toSubgroup)
    (W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens)
    (hW : IsAffineOpen W)
    (b : Γ((U : Scheme), qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W))
    (hb : ∀ k, InvarianceTransfer.secMap
      (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
      (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
      (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
      k W b = b) :
    ∃ a, (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W a = b := by
  have : IsIntegralHom (D K₂).proj := isIntegralHom_proj_of_finite_below hlim K₂ hF
  have : ∀ {i j : LevelsBelow K₂} (h : i ⟶ j), IsAffineHom ((belowLevelDiagram D K₂).map h) :=
    fun {i j} h => by
      have := hF (H := i.1) (H' := j.1) (leOfHom h) j.2
      show IsAffineHom (D.transition (leOfHom h)); infer_instance
  have hqI := qU_isIntegralHom ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc
  have hQ := hgood.2 K₂.toSubgroup le_rfl hK hWc₂ (D K₂).isQuotient
  refine InvariantQuotientScheme.exists_app_of_isQuotient _ _ _ (fun W hW b =>
    FiberOrbit.finite_range_secMap _ _ _ (GeometricLevelQuotient.τ_one _ _)
      (GeometricLevelQuotient.τ_mul _ _) W b
      (SectionContinuity.qU_isOpen_stab D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hϕc W hW b))
    (fun g hg => hQ.universal g (fun γ hγ => hg ⟨γ, hγ⟩)) W hW b hb

end VasiuICM.FiniteLevel.InducedQuotient
