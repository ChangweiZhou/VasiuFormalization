import RequestProject.Conditional.Va3InducedQuotientVia

/-!
# The induced finite-level models of a closed open piece (Va3 6.2.3, direction 1)

`Γ₁ = G₁(𝔸_f^{(p)})` acts through `ϕ` on a piece `U` of the full model `M` of `(G₂,X₂)`. A level
`K₂ ⊇ ϕ(K₁)` is *good for `K₁`* when every element of `K₂` moving a point of `U` into `U` acts on
`U` as an element of `ϕ(K₁)` does. This is the finite-level content of Va3 Remark 3.2.14
([De1, 1.15]: the map `Sh_{K₁}(G₁) → Sh_{K₂}(G₂)` is a closed embedding for `K₂` small enough), which
the repository does not prove (open item OPEN-1 of roadmap step 5). For a good level whose
translates of `U` form a closed set, the quotient `U/K₁` exists and is a closed open subscheme of
`M/K₂` (`InducedQuotient.exists_openClosed_embedding_of_actsAs`).

Goodness passes to every smaller level `K₂'' ⊇ ϕ(K₁)` (`IsGood.mono`).
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

/-- `K₂` is good for `K₁`. -/
def IsGood (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) : Prop :=
  K₁.map ϕ ≤ K₂ ∧ ∀ k ∈ K₂, ∀ x ∈ (U : Set M), (ρ k).toHom.base x ∈ (U : Set M) →
    ∃ γ ∈ K₁, U.ι ≫ (ρ k).toHom = U.ι ≫ (ρ (ϕ γ)).toHom

theorem IsGood.mono {K₁ : Subgroup Γ₁} {K₂ K₂' : Subgroup Γ} (h : IsGood ρ ϕ U K₁ K₂)
    (hle : K₂' ≤ K₂) (hK₁ : K₁.map ϕ ≤ K₂') : IsGood ρ ϕ U K₁ K₂' :=
  ⟨hK₁, fun k hk x hx hkx => h.2 k (hle hk) x hx hkx⟩

include hU in
@[reassoc] theorem ι_ρϕ (γ : Γ₁) :
    U.ι ≫ (ρ (ϕ γ)).toHom = restrictHom ρ ϕ.range U hU ⟨γ, rfl⟩ ≫ U.ι :=
  (restrictHom_ι ρ ϕ.range U hU _).symm

/-- The elements of `K₂` acting on `U` as an element of `ϕ(K₁)`. -/
def actsAs (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) : Subgroup Γ where
  carrier := {k | k ∈ K₂ ∧ ∃ γ ∈ K₁, U.ι ≫ (ρ k).toHom = U.ι ≫ (ρ (ϕ γ)).toHom}
  one_mem' := ⟨K₂.one_mem, 1, K₁.one_mem, by simp⟩
  mul_mem' := by
    rintro k k' ⟨hk, γ, hγ, hkγ⟩ ⟨hk', γ', hγ', hkγ'⟩
    refine ⟨K₂.mul_mem hk hk', γ * γ', K₁.mul_mem hγ hγ', ?_⟩
    rw [map_mul, AutOver.toHom_mul, reassoc_of% hkγ', ι_ρϕ_assoc ρ ϕ U hU γ', hkγ,
      ← ι_ρϕ_assoc ρ ϕ U hU γ', ← AutOver.toHom_mul, ← map_mul, ← map_mul]
  inv_mem' := by
    rintro k ⟨hk, γ, hγ, hkγ⟩
    refine ⟨K₂.inv_mem hk, γ⁻¹, K₁.inv_mem hγ, ?_⟩
    have h1 : U.ι ≫ (ρ (ϕ γ⁻¹)).toHom ≫ (ρ k).toHom = U.ι := by
      rw [ι_ρϕ_assoc ρ ϕ U hU γ⁻¹, hkγ, ← ι_ρϕ_assoc ρ ϕ U hU γ⁻¹, ← AutOver.toHom_mul,
        ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, AutOver.toHom_one,
        Category.comp_id]
    have h2 := congrArg (· ≫ (ρ k⁻¹).toHom) h1
    simp only [Category.assoc] at h2
    rw [← h2, ← AutOver.toHom_mul (ρ k⁻¹) (ρ k), ← map_mul, inv_mul_cancel, map_one,
      AutOver.toHom_one, Category.comp_id]

theorem actsAs_le (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) : actsAs ρ ϕ U hU K₁ K₂ ≤ K₂ :=
  fun _ hk => hk.1

theorem actsAs_stable (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) :
    ∀ l ∈ actsAs ρ ϕ U hU K₁ K₂, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M) := by
  rintro l ⟨-, γ, -, hlγ⟩ x hx
  obtain ⟨z, rfl⟩ : x ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hx
  rw [← Scheme.Hom.comp_apply, hlγ, Scheme.Hom.comp_apply]
  exact hU _ ⟨γ, rfl⟩ _ hx

/-- **The induced level.** For `K₂` good for `K₁`, with closed union of translates, the quotient
`U → V ⊆ M/K₂` of `U` by `K₁`. -/
def inducedLevel (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) (hgood : IsGood ρ ϕ U K₁ K₂)
    (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) :
    FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁ :=
  ⟨_, iU U (translates ρ U K₂) (le_translates ρ U K₂) ≫
      p ρ K₂ (translates ρ U K₂) hWc (translates_stable ρ U K₂) hπ,
    isQuotient_via_of_actsAs ρ ϕ U hU K₁ (actsAs ρ ϕ U hU K₁ K₂) (actsAs_stable ρ ϕ U hU K₁ K₂)
      (fun γ hγ => ⟨hgood.1 ⟨γ, hγ, rfl⟩, γ, hγ, rfl⟩) (fun l hl => hl.2)
      (isQuotient_iU_p ρ K₂ (actsAs ρ ϕ U hU K₁ K₂) U (translates ρ U K₂)
        (actsAs_stable ρ ϕ U hU K₁ K₂)
        (fun k hk x hx hkx => ⟨hk, hgood.2 k hk x hx hkx⟩)
        (fun x hx => (mem_translates ρ U K₂ x).1 hx) hWc (translates_stable ρ U K₂)
        (le_translates ρ U K₂) (actsAs_le ρ ϕ U hU K₁ K₂) hπ)⟩

/-- The closed open piece of `M/K₂` carrying the induced level. -/
def inducedPiece (K₂ : Subgroup Γ) (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) : Q.Opens :=
  V ρ K₂ (translates ρ U K₂) hWc (translates_stable ρ U K₂) hπ

theorem inducedLevel_Q (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) (hgood : IsGood ρ ϕ U K₁ K₂)
    (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) :
    (inducedLevel ρ ϕ U hU K₁ K₂ hgood hWc hπ).Q = (inducedPiece ρ U K₂ hWc hπ : Scheme) := rfl

@[reassoc] theorem inducedLevel_proj_ι (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ)
    (hgood : IsGood ρ ϕ U K₁ K₂) (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) :
    (inducedLevel ρ ϕ U hU K₁ K₂ hgood hWc hπ).proj ≫ (inducedPiece ρ U K₂ hWc hπ).ι =
      U.ι ≫ π := by
  show (iU U _ (le_translates ρ U K₂) ≫ p ρ K₂ _ hWc _ hπ) ≫
    (V ρ K₂ (translates ρ U K₂) hWc (translates_stable ρ U K₂) hπ).ι = _
  rw [Category.assoc, p_ι, iU_ι_assoc]

theorem isClosed_inducedPiece (K₂ : Subgroup Γ)
    (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) :
    IsClosed ((inducedPiece ρ U K₂ hWc hπ : Q.Opens) : Set Q) :=
  isClosed_V ρ _ hWc _ hπ

/-- The projection to an induced level is surjective when `M → M/K₂` is. -/
theorem inducedLevel_proj_surjective (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ)
    (hgood : IsGood ρ ϕ U K₁ K₂) (hWc : IsClosed ((translates ρ U K₂ : M.Opens) : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) (hs : Surjective π) :
    Surjective (inducedLevel ρ ϕ U hU K₁ K₂ hgood hWc hπ).proj := by
  constructor
  intro v
  obtain ⟨m, hm⟩ := hs.surj ((inducedPiece ρ U K₂ hWc hπ).ι v)
  have hmW : m ∈ ((translates ρ U K₂ : M.Opens) : Set M) := by
    have hpre := preimage_V ρ K₂ (translates ρ U K₂) hWc (translates_stable ρ U K₂) hπ
    have : m ∈ π ⁻¹ᵁ (V ρ K₂ (translates ρ U K₂) hWc (translates_stable ρ U K₂) hπ).ι.opensRange :=
      ⟨v, hm.symm⟩
    rw [hpre] at this
    obtain ⟨w, hw⟩ := this
    rw [← hw, ← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
  obtain ⟨k, hk, hkm⟩ := (mem_translates ρ U K₂ m).1 hmW
  obtain ⟨z, hz⟩ : (ρ k).toHom.base m ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hkm
  refine ⟨z, (inducedPiece ρ U K₂ hWc hπ).ι.isOpenEmbedding.injective ?_⟩
  have h1 := congrArg (fun φ => φ.base z) (inducedLevel_proj_ι ρ ϕ U hU K₁ K₂ hgood hWc hπ)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h1
  erw [h1, hz]
  rw [← Scheme.Hom.comp_apply, hπ.invariant k hk, hm]

end VasiuICM.FiniteLevel.InducedQuotient

