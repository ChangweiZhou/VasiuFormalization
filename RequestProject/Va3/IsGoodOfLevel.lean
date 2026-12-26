import RequestProject.Va3.IsGeometricInduced

/-!
# Goodness is decided at the level itself (Va3 3.2.15 / 6.2.3, direction 1)

If, at one level `K₂ ⊇ ϕ(K₁)`, the morphism `U → V₂` onto the image of `U` in `M/K₂` is the
quotient of `U` by `K₁`, then the same holds at every level `K₂'` with `ϕ(K₁) ⊆ K₂' ⊆ K₂`, for every
quotient `M → M/K₂'`; that is, `K₂` is good for `K₁` (`IsGood`).

Existence: a `K₁`-invariant `g : U → T` factors as `U → V₂ → T`; the map `W' → W₂ → V₂ → T` on the
union `W'` of the `K₂'`-translates of `U` is `K₂'`-invariant, so it descends to `V'`.
Uniqueness: `W'` is covered by the pieces `k⁻¹ U` (`k ∈ K₂'`), on which `W' → V'` factors through
`U → V'`, and `W' → V'` is a quotient.

So the clause of `IsGood` at the smaller levels, including the ones that are not open, needs no
hypothesis: only the level `K₂` (a level of the full model in the application) matters.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

theorem translates_mono {K K' : Subgroup Γ} (h : K' ≤ K) : translates ρ U K' ≤ translates ρ U K :=
  fun x hx => by
    obtain ⟨k, hk, hkx⟩ := (mem_translates ρ U K' x).1 hx
    exact (mem_translates ρ U K x).2 ⟨k, h hk, hkx⟩

/-- **Goodness from the level itself.** -/
theorem isGood_of_level (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) (hK : K₁.map ϕ ≤ K₂)
    (hWc₂ : IsClosed ((translates ρ U K₂ : M.Opens) : Set M)) {Q₂ : Scheme.{u}} {π₂ : M ⟶ Q₂}
    (hπ₂ : IsFiniteLevelQuotient ρ K₂ π₂)
    (hq₂ : IsFiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁ (qU ρ U K₂ hWc₂ hπ₂)) :
    IsGood ρ ϕ U hU K₁ K₂ := by
  refine ⟨hK, fun K₂' hle hK' hWc' Q' π' hπ' => ?_⟩
  set W' := translates ρ U K₂'
  set W₂ := translates ρ U K₂
  have hWW : W' ≤ W₂ := translates_mono ρ U hle
  have hW' := translates_stable ρ U K₂'
  have hW₂ := translates_stable ρ U K₂
  have hcover' : ∀ x ∈ (W' : Set M), ∃ k ∈ K₂', (ρ k).toHom.base x ∈ (U : Set M) :=
    fun x hx => (mem_translates ρ U K₂' x).1 hx
  have hp' := isQuotient_p ρ K₂' W' hWc' hW' hπ'
  have hp₂ := isQuotient_p ρ K₂ W₂ hWc₂ hW₂ hπ₂
  have hiU : iU U W' (le_translates ρ U K₂') ≫ M.homOfLE hWW = iU U W₂ (le_translates ρ U K₂) := by
    rw [← cancel_mono W₂.ι, Category.assoc, Scheme.homOfLE_ι, iU_ι, iU_ι]
  have hres : ∀ γ (hγ : γ ∈ K₂'), restrictHom ρ K₂' W' hW' hγ ≫ M.homOfLE hWW =
      M.homOfLE hWW ≫ restrictHom ρ K₂ W₂ hW₂ (hle hγ) := by
    intro γ hγ
    rw [← cancel_mono W₂.ι, Category.assoc, Scheme.homOfLE_ι, restrictHom_ι, Category.assoc,
      restrictHom_ι, Scheme.homOfLE_ι_assoc]
  refine ⟨qU_invariant ρ ϕ U hU K₁ K₂' hWc' hπ' hK', fun T g hg => ?_⟩
  obtain ⟨h₂, hh₂, -⟩ := hq₂.universal g hg
  -- the map on `W'`
  let G : (W' : Scheme) ⟶ T := M.homOfLE hWW ≫ p ρ K₂ W₂ hWc₂ hW₂ hπ₂ ≫ h₂
  have hG : ∀ γ ∈ (⊤ : Subgroup K₂'), (restrictAction ρ K₂' W' hW' γ).toHom ≫ G = G := by
    rintro ⟨γ, hγ⟩ -
    change restrictHom ρ K₂' W' hW' hγ ≫ G = G
    have hinv₂ := hp₂.invariant ⟨γ, hle hγ⟩ trivial
    change restrictHom ρ K₂ W₂ hW₂ (hle hγ) ≫ p ρ K₂ W₂ hWc₂ hW₂ hπ₂ =
      p ρ K₂ W₂ hWc₂ hW₂ hπ₂ at hinv₂
    simp only [G]
    rw [reassoc_of% (hres γ hγ), reassoc_of% hinv₂]
  refine ⟨hp'.desc G hG, ?_, ?_⟩
  · change (iU U W' (le_translates ρ U K₂') ≫ p ρ K₂' W' hWc' hW' hπ') ≫ hp'.desc G hG = g
    rw [Category.assoc, IsFiniteLevelQuotient.proj_desc]
    simp only [G]
    rw [reassoc_of% hiU]
    exact hh₂
  · intro a ha
    beta_reduce at ha
    apply hp'.hom_ext
    rw [IsFiniteLevelQuotient.proj_desc]
    apply hom_ext_of_pieces ρ K₂' U W' hcover'
    intro k
    have hpk := hp'.invariant ⟨k.1, k.2⟩ trivial
    change restrictHom ρ K₂' W' hW' k.2 ≫ p ρ K₂' W' hWc' hW' hπ' =
      p ρ K₂' W' hWc' hW' hπ' at hpk
    have hGk := hG ⟨k.1, k.2⟩ trivial
    change restrictHom ρ K₂' W' hW' k.2 ≫ G = G at hGk
    rw [← hpk, ← hGk, ← Category.assoc, ← Category.assoc,
      piece_ι_restrictHom ρ K₂' U W' hW' (le_translates ρ U K₂'), Category.assoc, Category.assoc,
      ← Category.assoc (iU U W' (le_translates ρ U K₂')), ha]
    simp only [G]
    rw [piece_ι_restrictHom_assoc ρ K₂' U W' hW' (le_translates ρ U K₂'), reassoc_of% hiU, ← hh₂,
      qU, Category.assoc]

/-- **`IsGood` from one level.** At the level `K₂` with a quotient `π₂ : M → M/K₂` that is integral
and surjective onto a reduced scheme: if sections of `U` over preimages of affine opens of its image
have open stabilisers in `K₁` and the `K₁`-invariant ones are pulled back, `K₂` is good for `K₁`. -/
theorem isGood_of_level_sections (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ) [TopologicalSpace K₁]
    [CompactSpace K₁] [TotallyDisconnectedSpace K₁] [IsTopologicalGroup K₁]
    (hUc : IsClosed (U : Set M)) (hK : K₁.map ϕ ≤ K₂)
    (hWc₂ : IsClosed ((translates ρ U K₂ : M.Opens) : Set M)) {Q₂ : Scheme.{u}} {π₂ : M ⟶ Q₂}
    (hπ₂ : IsFiniteLevelQuotient ρ K₂ π₂) [IsIntegralHom π₂] [IsReduced Q₂]
    (hs : Function.Surjective π₂)
    (hcont : ∀ W : (V ρ K₂ (translates ρ U K₂) hWc₂ (translates_stable ρ U K₂) hπ₂ :
        Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂ hWc₂ hπ₂ ⁻¹ᵁ W),
      IsOpen {k : K₁ | InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂ hWc₂ hπ₂)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂ hWc₂ hπ₂ hK k.1 k.2) k W b = b})
    (hinv : ∀ W : (V ρ K₂ (translates ρ U K₂) hWc₂ (translates_stable ρ U K₂) hπ₂ :
        Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂ hWc₂ hπ₂ ⁻¹ᵁ W),
      (∀ k, InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂ hWc₂ hπ₂)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂ hWc₂ hπ₂ hK k.1 k.2) k W b = b) →
        ∃ a, (qU ρ U K₂ hWc₂ hπ₂).app W a = b) :
    IsGood ρ ϕ U hU K₁ K₂ :=
  isGood_of_level ρ ϕ U hU K₁ K₂ hK hWc₂ hπ₂
    (isGeometric_qU ρ ϕ U hU K₁ K₂ hWc₂ hπ₂ hUc hs hK hcont hinv).isFiniteLevelQuotient

end VasiuICM.FiniteLevel.InducedQuotient
