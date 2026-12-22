import RequestProject.Conditional.FiniteLevelQuotientFactorization

/-!
# Two-stage finite-level quotients

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(2): the finite-level quotients `𝓜/H` of an
  integral model by a compact open subgroup, and the transition morphisms.
* `Va3_src/Va3_2003.tex`, §3.4.5: "`𝓜/H₀` is the quotient of `𝓜/H̃₀` by the
  finite group `H₀/H̃₀`".

`FiniteLevelQuotientFactorization` formalizes §3.4.5 as a transport principle
for one quotient.  This module formalizes the *tower* it describes:

* `IsFiniteLevelQuotient.transportIso` — a finite-level quotient can be
  transported along an isomorphism of models, which is how a quotient of a
  *concrete* model becomes a quotient of the abstractly given finite level
  `𝓜/H̃₀` identified with it;
* `IsFiniteLevelQuotient.existsUnique_twoStage` — the composite
  `𝓜 ⟶ 𝓜/H̃₀ ⟶ (𝓜/H̃₀)/(H₀/H̃₀)` has the expected universal property: a
  morphism out of `𝓜` which is invariant under `H̃₀` and whose descent is
  invariant under the finite group factors uniquely through the composite;
* `invariant_twoStage` — the composite is invariant under `H̃₀`.

Nothing is postulated: everything is derived from the universal property
`IsFiniteLevelQuotient`.
-/

universe u v w

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

variable {Γ : Type v} {Δ : Type w} [Group Γ] [Group Δ]
variable {S M : Scheme.{u}} {f : M ⟶ S}

/-- **Transport of a finite-level quotient along an isomorphism of models.**

If `e : N ≅ M` identifies a model `N` with `M`, and the level acts on `N` by
conjugating its action on `M`, then composing `e` with a quotient projection of
`M` gives a quotient projection of `N` by the same level. -/
theorem IsFiniteLevelQuotient.transportIso {ρ : HeckeAction Γ f} {H : Subgroup Γ}
    {Q : Scheme.{u}} {π : M ⟶ Q} (h : IsFiniteLevelQuotient ρ H π)
    {N : Scheme.{u}} {g : N ⟶ S} (e : N ≅ M) (σ : HeckeAction Γ g)
    (hσ : ∀ γ ∈ H, (σ γ).toHom = e.hom ≫ (ρ γ).toHom ≫ e.inv) :
    IsFiniteLevelQuotient σ H (e.hom ≫ π) where
  invariant := by
    intro γ hγ
    have hinv : (ρ γ).toHom ≫ π = π := h.invariant γ hγ
    rw [hσ γ hγ]
    simp [hinv]
  universal := by
    intro T g' hg'
    have hu : ∀ γ ∈ H, (ρ γ).toHom ≫ (e.inv ≫ g') = e.inv ≫ g' := by
      intro γ hγ
      have h1 : (e.hom ≫ (ρ γ).toHom ≫ e.inv) ≫ g' = g' := by
        rw [← hσ γ hγ]; exact hg' γ hγ
      calc (ρ γ).toHom ≫ e.inv ≫ g'
          = e.inv ≫ (e.hom ≫ (ρ γ).toHom ≫ e.inv) ≫ g' := by simp
        _ = e.inv ≫ g' := by rw [h1]
    obtain ⟨k, hk, huniq⟩ := h.universal (e.inv ≫ g') hu
    refine ⟨k, ?_, ?_⟩
    · show (e.hom ≫ π) ≫ k = g'
      rw [Category.assoc, hk, Iso.hom_inv_id_assoc]
    · intro k' hk'
      refine huniq k' ?_
      have hcomp := congrArg (fun z => e.inv ≫ z) hk'
      simpa using! hcomp

/-- **The two-stage quotient of [Va3, §3.4.5] has the expected universal
property.**

A morphism out of the model which is invariant under the level `H` and whose
descent to `𝓜/H` is invariant under the further group `Δ` factors uniquely
through the composite `𝓜 ⟶ 𝓜/H ⟶ (𝓜/H)/Δ`. -/
theorem IsFiniteLevelQuotient.existsUnique_twoStage
    {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q₁ Q₂ : Scheme.{u}} {π₁ : M ⟶ Q₁}
    (h₁ : IsFiniteLevelQuotient ρ H π₁)
    {τ : HeckeAction Δ h₁.structMor} {π₂ : Q₁ ⟶ Q₂}
    (h₂ : IsFiniteLevelQuotient τ ⊤ π₂)
    {T : Scheme.{u}} (g : M ⟶ T) (hgH : ∀ γ ∈ H, (ρ γ).toHom ≫ g = g)
    (hgΔ : ∀ d : Δ, (τ d).toHom ≫ h₁.desc g hgH = h₁.desc g hgH) :
    ∃! k : Q₂ ⟶ T, π₁ ≫ π₂ ≫ k = g := by
  obtain ⟨k, hk, huniq⟩ := h₂.universal (h₁.desc g hgH) (fun d _ => hgΔ d)
  refine ⟨k, ?_, ?_⟩
  · show π₁ ≫ π₂ ≫ k = g
    rw [hk]
    exact h₁.proj_desc g hgH
  · intro k' hk'
    refine huniq k' ?_
    exact (h₁.universal g hgH).unique hk' (h₁.proj_desc g hgH)

/-- The two-stage projection is invariant under the level of the first
stage. -/
theorem IsFiniteLevelQuotient.invariant_twoStage
    {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q₁ Q₂ : Scheme.{u}} {π₁ : M ⟶ Q₁}
    (h₁ : IsFiniteLevelQuotient ρ H π₁) (π₂ : Q₁ ⟶ Q₂) :
    ∀ γ ∈ H, (ρ γ).toHom ≫ π₁ ≫ π₂ = π₁ ≫ π₂ := by
  intro γ hγ
  rw [← Category.assoc, h₁.invariant γ hγ]

end VasiuICM.FiniteLevel
