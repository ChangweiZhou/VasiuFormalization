import RequestProject.Conditional.Va3InducedQuotient

/-!
# The induced quotient for a group acting through a homomorphism

Source: Va3, Lemma 6.2.3 (`Va2.tex` l. 4710). `Γ₁ = G₁(𝔸_f^{(p)})` acts on the closed open piece
`U ⊆ M₂` through `ϕ : Γ₁ → Γ₂`. If the stabilizer of `U` in `K₂` is `ϕ(K₁)`, the quotient of `U` by
`K₁` (for the `Γ₁`-action) is the quotient of `U` by `ϕ(K₁)` (for the restricted `Γ₂`-action),
hence the closed open piece of `M₂/K₂` given by `InducedQuotient.isQuotient_iU_p`.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

/-- `Γ₁` acting on `U` through `ϕ`. -/
def restrictActionVia : HeckeAction Γ₁ (U.ι ≫ f) :=
  (restrictAction ρ ϕ.range U hU).comp ϕ.rangeRestrict

theorem restrictActionVia_toHom (γ : Γ₁) :
    (restrictActionVia ρ ϕ U hU γ).toHom = restrictHom ρ ϕ.range U hU ⟨γ, rfl⟩ := rfl

@[reassoc] theorem restrictActionVia_ι (γ : Γ₁) :
    (restrictActionVia ρ ϕ U hU γ).toHom ≫ U.ι = U.ι ≫ (ρ (ϕ γ)).toHom :=
  restrictHom_ι ρ ϕ.range U hU (ϕ.rangeRestrict γ).2

/-- **Change of acting group.** A quotient of `U` by `L = ϕ(K₁)` for the restricted `Γ`-action
is a quotient of `U` by `K₁` for the `Γ₁`-action. -/
theorem isQuotient_via (K₁ : Subgroup Γ₁) (L : Subgroup Γ)
    (hLU : ∀ l ∈ L, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M))
    (hL : L = K₁.map ϕ) {Q : Scheme.{u}} {q : (U : Scheme) ⟶ Q}
    (hq : IsFiniteLevelQuotient (restrictAction ρ L U hLU) ⊤ q) :
    IsFiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁ q := by
  have hmem : ∀ γ ∈ K₁, ϕ γ ∈ L := fun γ hγ => hL ▸ Subgroup.mem_map_of_mem ϕ hγ
  have heq : ∀ γ (hγ : γ ∈ K₁), (restrictActionVia ρ ϕ U hU γ).toHom =
      (restrictAction ρ L U hLU ⟨ϕ γ, hmem γ hγ⟩).toHom := fun γ hγ =>
    restrictHom_eq ρ U hU hLU (ϕ.rangeRestrict γ).2 (hmem γ hγ)
  refine ⟨fun γ hγ => ?_, fun T g hg => ?_⟩
  · rw [heq γ hγ]; exact hq.invariant _ trivial
  · refine hq.universal g ?_
    rintro ⟨l, hl⟩ -
    rw [hL] at hl
    obtain ⟨γ, hγ, rfl⟩ := hl
    rw [← heq γ hγ]; exact hg γ hγ

theorem isClosed_V {H : Subgroup Γ} (W : M.Opens) (hWc : IsClosed (W : Set M))
    (hW : ∀ γ ∈ H, ∀ x ∈ (W : Set M), (ρ γ).toHom.base x ∈ (W : Set M))
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ H π) :
    IsClosed ((V ρ H W hWc hW hπ : Q.Opens) : Set Q) := by
  have hr : IsClosed (Set.range
      (coprod.inl : (⊤_ Scheme.{u}) ⟶ (⊤_ Scheme.{u}) ⨿ (⊤_ Scheme.{u})).base) := by
    rw [(isCompl_range_inl_inr (⊤_ Scheme.{u}) (⊤_ Scheme.{u})).eq_compl]
    exact (coprod.inr : (⊤_ Scheme.{u}) ⟶ (⊤_ Scheme.{u}) ⨿
      (⊤_ Scheme.{u})).isOpenEmbedding.isOpen_range.isClosed_compl
  exact hr.preimage (e ρ H W hWc hW hπ).continuous

/-- **Va3 6.2.3, finite level.** Let `Γ₁` act on the closed open piece `U ⊆ M` through `ϕ`, let
`π : M → M/K₂` be a quotient, let `W ⊇ U` be a `K₂`-stable closed open piece covered by the
`K₂`-translates of `U`, and suppose a translate `k·U` meets `U` only for `k ∈ ϕ(K₁) ≤ K₂`. Then every
quotient `D` of `U` by `K₁` embeds into `M/K₂` as a closed open subscheme compatibly with `π`. -/
theorem exists_openClosed_embedding (K₁ : Subgroup Γ₁) (K₂ : Subgroup Γ)
    (hLK : K₁.map ϕ ≤ K₂)
    (hL : ∀ k ∈ K₂, ∀ x ∈ (U : Set M), (ρ k).toHom.base x ∈ (U : Set M) → k ∈ K₁.map ϕ)
    (W : M.Opens) (hWc : IsClosed (W : Set M))
    (hW : ∀ γ ∈ K₂, ∀ x ∈ (W : Set M), (ρ γ).toHom.base x ∈ (W : Set M))
    (hcover : ∀ x ∈ (W : Set M), ∃ k ∈ K₂, (ρ k).toHom.base x ∈ (U : Set M)) (hUW : U ≤ W)
    {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π)
    (D : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁) :
    ∃ j : D.Q ⟶ Q, IsOpenImmersion j ∧ IsClosedImmersion j ∧ D.proj ≫ j = U.ι ≫ π := by
  have hLU : ∀ l ∈ K₁.map ϕ, ∀ x ∈ (U : Set M), (ρ l).toHom.base x ∈ (U : Set M) :=
    fun l hl => hU l (by obtain ⟨γ, -, rfl⟩ := hl; exact ⟨γ, rfl⟩)
  let D' : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁ :=
    ⟨_, iU U W hUW ≫ p ρ K₂ W hWc hW hπ, isQuotient_via ρ ϕ U hU K₁ (K₁.map ϕ) hLU rfl
      (isQuotient_iU_p ρ K₂ (K₁.map ϕ) U W hLU hL hcover hWc hW hUW hLK hπ)⟩
  have hC : IsClosedImmersion (V ρ K₂ W hWc hW hπ).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact isClosed_V ρ W hWc hW hπ)
  refine ⟨(FiniteLevelQuotient.comparisonIso D D').hom ≫ (V ρ K₂ W hWc hW hπ).ι,
    inferInstance, inferInstance, ?_⟩
  rw [FiniteLevelQuotient.comparisonIso_hom, FiniteLevelQuotient.proj_comparison_assoc]
  change (iU U W hUW ≫ p ρ K₂ W hWc hW hπ) ≫ _ = _
  rw [Category.assoc, p_ι, iU_ι_assoc]

end VasiuICM.FiniteLevel.InducedQuotient

