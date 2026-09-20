import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# Finite-level quotients through a factorization of the level action

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(2): the finite-level quotients `𝓜 / H` of an
  integral model by a compact open subgroup `H` of the prime-to-`p` group, and
  the transition morphisms between them.
* `Va3_src/Va3_2003.tex`, §3.4.5 ("cf. the definition of a continuous action"):
  `𝓜/H₀` *is* the quotient of `𝓜/H̃₀` by the **finite** group `H₀/H̃₀`.

The source statement of §3.4.5 is exactly the bridge formalized here: when the
action of a compact open subgroup `H` on the model factors, through a
homomorphism `φ : Γ →* Δ` mapping `H` **onto** a finite group `Δ`, into an
action of `Δ`, then a quotient of the model by the whole of `Δ` *is* a quotient
of the model by the level `H`.  In the modular application `Γ` is the ambient
finite-adelic group `G₂(𝔸_f)`, `H` is the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`, and `Δ = H₀⁺/K(3)` is the order-two deck group, so that the
integral deck quotient of the level-three model becomes an actual finite-level
quotient by `H₀⁺`.

Nothing here is postulated: both directions are derived from the universal
property `VasiuICM.FiniteLevel.IsFiniteLevelQuotient`.
-/

universe u v w

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

variable {Γ : Type v} {Δ : Type w} [Group Γ] [Group Δ]
variable {S M : Scheme.{u}} {f : M ⟶ S}

/-- **A quotient by the whole of `Δ` is a quotient by a level `H` whose action
factors through a surjection `H ↠ Δ`** ([Va3, §3.4.5]: `𝓜/H₀` is the quotient
of `𝓜/H̃₀` by the finite group `H₀/H̃₀`).

The hypotheses are exactly the two clauses of that source sentence: the action
of the level `H` is the `Δ`-action read through `φ` (`hfact`), and every element
of `Δ` is realized by an element of the level (`hsurj`). -/
theorem IsFiniteLevelQuotient.of_factorization {ρ : HeckeAction Γ f} {σ : HeckeAction Δ f}
    {H : Subgroup Γ} (φ : Γ →* Δ) (hfact : ∀ γ ∈ H, ρ γ = σ (φ γ))
    (hsurj : ∀ δ : Δ, ∃ γ ∈ H, φ γ = δ) {Q : Scheme.{u}} {π : M ⟶ Q}
    (h : IsFiniteLevelQuotient σ ⊤ π) : IsFiniteLevelQuotient ρ H π where
  invariant := by
    intro γ hγ
    rw [hfact γ hγ]
    exact h.invariant _ (Subgroup.mem_top _)
  universal := by
    intro T g hg
    refine h.universal g ?_
    intro δ _
    obtain ⟨γ, hγ, rfl⟩ := hsurj δ
    rw [← hfact γ hγ]
    exact hg γ hγ

/-- The packaged form of `IsFiniteLevelQuotient.of_factorization`: the actual
finite-level quotient datum `𝓜/H` obtained from an actual finite-level quotient
datum for the group `Δ` through which the level acts ([Va3, §3.2.3(2)],
[Va3, §3.4.5]). -/
noncomputable def FiniteLevelQuotient.ofFactorization {ρ : HeckeAction Γ f} {σ : HeckeAction Δ f}
    {H : Subgroup Γ} (φ : Γ →* Δ) (hfact : ∀ γ ∈ H, ρ γ = σ (φ γ))
    (hsurj : ∀ δ : Δ, ∃ γ ∈ H, φ γ = δ) (D : FiniteLevelQuotient σ ⊤) :
    FiniteLevelQuotient ρ H where
  Q := D.Q
  proj := D.proj
  isQuotient := IsFiniteLevelQuotient.of_factorization φ hfact hsurj D.isQuotient

@[simp] theorem FiniteLevelQuotient.ofFactorization_proj {ρ : HeckeAction Γ f}
    {σ : HeckeAction Δ f} {H : Subgroup Γ} (φ : Γ →* Δ) (hfact : ∀ γ ∈ H, ρ γ = σ (φ γ))
    (hsurj : ∀ δ : Δ, ∃ γ ∈ H, φ γ = δ) (D : FiniteLevelQuotient σ ⊤) :
    (FiniteLevelQuotient.ofFactorization φ hfact hsurj D).proj = D.proj := rfl

/-- The structure morphism of the transported quotient over the arithmetic base
is the structure morphism of the original one: both are the unique factorization
of `f : 𝓜 ⟶ S` through the same projection. -/
theorem FiniteLevelQuotient.ofFactorization_structMor {ρ : HeckeAction Γ f}
    {σ : HeckeAction Δ f} {H : Subgroup Γ} (φ : Γ →* Δ) (hfact : ∀ γ ∈ H, ρ γ = σ (φ γ))
    (hsurj : ∀ δ : Δ, ∃ γ ∈ H, φ γ = δ) (D : FiniteLevelQuotient σ ⊤) :
    (FiniteLevelQuotient.ofFactorization φ hfact hsurj D).structMor = D.structMor :=
  D.isQuotient.hom_ext
    (((FiniteLevelQuotient.ofFactorization φ hfact hsurj D).proj_structMor).trans
      D.proj_structMor.symm)

/-- **Conversely, a quotient by the level `H` is a quotient by the group `Δ`**
through which the level acts.  Together with `of_factorization` this says that
the two universal properties of [Va3, §3.4.5] are literally the same property,
so no information is lost in the transport. -/
theorem IsFiniteLevelQuotient.to_factorization {ρ : HeckeAction Γ f} {σ : HeckeAction Δ f}
    {H : Subgroup Γ} (φ : Γ →* Δ) (hfact : ∀ γ ∈ H, ρ γ = σ (φ γ))
    (hsurj : ∀ δ : Δ, ∃ γ ∈ H, φ γ = δ) {Q : Scheme.{u}} {π : M ⟶ Q}
    (h : IsFiniteLevelQuotient ρ H π) : IsFiniteLevelQuotient σ ⊤ π where
  invariant := by
    intro δ _
    obtain ⟨γ, hγ, rfl⟩ := hsurj δ
    rw [← hfact γ hγ]
    exact h.invariant γ hγ
  universal := by
    intro T g hg
    refine h.universal g ?_
    intro γ hγ
    rw [hfact γ hγ]
    exact hg _ (Subgroup.mem_top _)

end VasiuICM.FiniteLevel
