import RequestProject.Conditional.Va3InducedLevelSystem

/-!
# The piece `U` is the limit of its induced finite-level models (Va3 6.2.3, direction 1)

`U = lim_{K₁} U/K₁` (field `isLimitOfLevels` of `FullPrimeToPSourceConclusion`), from
`M = lim_{K₂} M/K₂`. A compatible family `g K₁ : Z → U/K₁` gives `Z → M/K₂` through
`K₁ = ϕ⁻¹ K₂`, hence `v : Z → M`; `v` lands in `U` because `U` is the intersection of the unions of
its `K₂`-translates (input `hsep`, continuity of the action of `G₂(𝔸_f^{(p)})`).
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type u} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

/-- The pull-back `ϕ⁻¹ K₂` as a level of `Γ₁`, for `ϕ` continuous with compact pull-backs of levels. -/
def comapLevel (hϕ : Continuous ϕ) (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (K₂ : CompactOpenSubgroup Γ) : CompactOpenSubgroup Γ₁ where
  toSubgroup := K₂.toSubgroup.comap ϕ
  isCompact' := hprop K₂
  isOpen' := K₂.isOpen.preimage hϕ

theorem comapLevel_map_le (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (K₂ : CompactOpenSubgroup Γ) : (comapLevel ϕ hϕ hprop K₂).toSubgroup.map ϕ ≤ K₂.toSubgroup :=
  Subgroup.map_comap_le _ _

/-- The canonical map `U/K₁ → M/K₂` for `ϕ(K₁) ≤ K₂`. -/
def toAmbient {K₁ : Subgroup Γ₁} (D : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁)
    {K₂ : Subgroup Γ} (hK : K₁.map ϕ ≤ K₂) {Q : Scheme.{u}} {π : M ⟶ Q}
    (hπ : IsFiniteLevelQuotient ρ K₂ π) : D.Q ⟶ Q :=
  D.isQuotient.desc (U.ι ≫ π) (fun γ hγ => by
    rw [← Category.assoc, restrictActionVia_ι, Category.assoc,
      hπ.invariant _ (hK ⟨γ, hγ, rfl⟩)])

@[reassoc] theorem proj_toAmbient {K₁ : Subgroup Γ₁}
    (D : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁)
    {K₂ : Subgroup Γ} (hK : K₁.map ϕ ≤ K₂) {Q : Scheme.{u}} {π : M ⟶ Q}
    (hπ : IsFiniteLevelQuotient ρ K₂ π) : D.proj ≫ toAmbient ρ ϕ U hU D hK hπ = U.ι ≫ π :=
  IsFiniteLevelQuotient.proj_desc _ _ _

theorem toAmbient_comp {K₁ : Subgroup Γ₁}
    (D : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁)
    {K₂ K₂' : Subgroup Γ} (hK : K₁.map ϕ ≤ K₂) (hK' : K₁.map ϕ ≤ K₂') {Q Q' : Scheme.{u}}
    {π : M ⟶ Q} {π' : M ⟶ Q'} (hπ : IsFiniteLevelQuotient ρ K₂ π)
    (hπ' : IsFiniteLevelQuotient ρ K₂' π') (t : Q ⟶ Q') (ht : π ≫ t = π') :
    toAmbient ρ ϕ U hU D hK hπ ≫ t = toAmbient ρ ϕ U hU D hK' hπ' := by
  apply D.isQuotient.hom_ext
  rw [proj_toAmbient_assoc, proj_toAmbient, ht]

theorem comp_toAmbient {K₁ K₁' : Subgroup Γ₁}
    (D : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁)
    (D' : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁')
    {K₂ : Subgroup Γ} (hK : K₁.map ϕ ≤ K₂) (hK' : K₁'.map ϕ ≤ K₂) {Q : Scheme.{u}}
    {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K₂ π) (τ : D.Q ⟶ D'.Q)
    (hτ : D.proj ≫ τ = D'.proj) :
    τ ≫ toAmbient ρ ϕ U hU D' hK' hπ = toAmbient ρ ϕ U hU D hK hπ := by
  apply D.isQuotient.hom_ext
  rw [reassoc_of% hτ, proj_toAmbient, proj_toAmbient]

variable (D₂ : FiniteLevelSystem ρ) (base₂ : CompactOpenSubgroup Γ) (base₁ : CompactOpenSubgroup Γ₁)
  (hbase : base₁.toSubgroup.map ϕ ≤ base₂.toSubgroup)
  (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
    IsGood ρ ϕ U hU K₁.toSubgroup K₂.toSubgroup)
  (hclosed : ∀ K₂ : CompactOpenSubgroup Γ, IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))
  (hϕ : Continuous ϕ) (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))

theorem toAmbient_system (K₁ : CompactOpenSubgroup Γ₁) :
    toAmbient ρ ϕ U hU (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁)
        (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁).1
        (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).isQuotient =
      (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι := by
  apply (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).isQuotient.hom_ext
  rw [proj_toAmbient]
  exact (system_proj_ι ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).symm

include hϕ hprop in
/-- **`U` is the limit of its induced finite-level models.** -/
theorem inducedSystem_isLimit
    (isLim₂ : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (D₂ K).Q),
      (∀ ⦃K K' : CompactOpenSubgroup Γ⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
        g K ≫ D₂.transition h = g K') →
      ∃! v : Z ⟶ M, ∀ K, v ≫ (D₂ K).proj = g K)
    (hs₂ : ∀ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ base₂.toSubgroup → Surjective (D₂ K₂).proj)
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ base₂.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (hsep : ∀ x : M, x ∉ (U : Set M) → ∃ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ base₂.toSubgroup ∧ x ∉ ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))
    ⦃Z : Scheme.{u}⦄
    (g : ∀ K₁ : CompactOpenSubgroup Γ₁,
      Z ⟶ (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).Q)
    (hg : ∀ ⦃K₁ K₁' : CompactOpenSubgroup Γ₁⦄ (h : K₁.toSubgroup ≤ K₁'.toSubgroup),
      g K₁ ≫ (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition h = g K₁') :
    ∃! v : Z ⟶ (U : Scheme),
      ∀ K₁, v ≫ (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).proj = g K₁ := by
  let c : CompactOpenSubgroup Γ → CompactOpenSubgroup Γ₁ := comapLevel ϕ hϕ hprop
  let g₂ : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (D₂ K).Q := fun K =>
    g (c K) ≫ toAmbient ρ ϕ U hU ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K)) (comapLevel_map_le ϕ hϕ hprop K) (D₂ K).isQuotient
  have hg₂ : ∀ ⦃K K' : CompactOpenSubgroup Γ⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
      g₂ K ≫ D₂.transition h = g₂ K' := by
    intro K K' h
    have hc : (c K).toSubgroup ≤ (c K').toSubgroup := Subgroup.comap_mono h
    simp only [g₂, Category.assoc]
    rw [toAmbient_comp ρ ϕ U hU ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K)) (comapLevel_map_le ϕ hϕ hprop K)
      ((Subgroup.map_mono hc).trans (comapLevel_map_le ϕ hϕ hprop K')) (D₂ K).isQuotient
      (D₂ K').isQuotient _ (FiniteLevelSystem.proj_transition D₂ h),
      ← comp_toAmbient ρ ϕ U hU ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K)) ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K')) _ (comapLevel_map_le ϕ hϕ hprop K')
        (D₂ K').isQuotient ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition hc) (FiniteLevelSystem.proj_transition (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) hc),
      reassoc_of% (hg hc)]
  obtain ⟨v₀, hv₀, hv₀u⟩ := isLim₂ g₂ hg₂
  have hland : Set.range v₀ ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    by_contra hz
    obtain ⟨K, hKb, hK⟩ := hsep _ hz
    have hcb : (c K).toSubgroup ≤ base₁.toSubgroup := hbase' K hKb
    have hsurj := inducedLevel_proj_surjective ρ ϕ U hU _ _
      (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood (c K)) (hclosed _)
      (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood (c K))).isQuotient
      (hs₂ _ (chosen_le ρ ϕ U hU base₂ base₁ hgood (c K) hcb))
    obtain ⟨u, hu⟩ := hsurj.surj (g (c K) z)
    apply hK
    have hpre := preimage_V ρ K.toSubgroup (translates ρ U K.toSubgroup) (hclosed K)
      (translates_stable ρ U K.toSubgroup) (D₂ K).isQuotient
    have hmem : v₀ z ∈ (D₂ K).proj ⁻¹ᵁ (V ρ K.toSubgroup (translates ρ U K.toSubgroup) (hclosed K)
        (translates_stable ρ U K.toSubgroup) (D₂ K).isQuotient).ι.opensRange := by
      refine ⟨p ρ K.toSubgroup (translates ρ U K.toSubgroup) (hclosed K)
        (translates_stable ρ U K.toSubgroup) (D₂ K).isQuotient
          (iU U (translates ρ U K.toSubgroup) (le_translates ρ U K.toSubgroup) u), ?_⟩
      have e1 : iU U (translates ρ U K.toSubgroup) (le_translates ρ U K.toSubgroup) ≫
          p ρ K.toSubgroup (translates ρ U K.toSubgroup) (hclosed K)
            (translates_stable ρ U K.toSubgroup) (D₂ K).isQuotient ≫
          (V ρ K.toSubgroup (translates ρ U K.toSubgroup) (hclosed K)
            (translates_stable ρ U K.toSubgroup) (D₂ K).isQuotient).ι = U.ι ≫ (D₂ K).proj := by
        rw [p_ι, iU_ι_assoc]
      have e2 := congrArg (fun φ => φ.base u) e1
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e2
      have e3 := congrArg (fun φ => φ.base u)
        (proj_toAmbient ρ ϕ U hU ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K)) (comapLevel_map_le ϕ hϕ hprop K) (D₂ K).isQuotient)
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e3
      have e4 := congrArg (fun φ => φ.base z) (hv₀ K)
      simp only [g₂, Scheme.Hom.comp_base, TopCat.comp_app] at e4
      change _ = (D₂ K).proj.base (v₀.base z)
      rw [e2, ← e3, e4]
      erw [hu]
    rw [hpre] at hmem
    obtain ⟨w, hw⟩ := hmem
    rw [← hw, ← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
  let v : Z ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι v₀ hland
  have hv : v ≫ U.ι = v₀ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨v, fun K₁ => ?_, fun v' hv' => ?_⟩
  · refine (cancel_mono ((systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι :
      ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) K₁).Q ⟶ _)).1 ?_
    set K := chosen ρ ϕ U hU base₂ base₁ hgood K₁
    have hle : K₁.toSubgroup ≤ (c K).toSubgroup := fun γ hγ =>
      (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁).1 ⟨γ, hγ, rfl⟩
    erw [Category.assoc, system_proj_ι, reassoc_of% hv, hv₀ K]
    simp only [g₂]
    rw [← hg hle, Category.assoc, comp_toAmbient ρ ϕ U hU ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) K₁) ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) (c K))
      (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁).1 (comapLevel_map_le ϕ hϕ hprop K)
      (D₂ K).isQuotient ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition hle) (FiniteLevelSystem.proj_transition (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) hle)]
    exact congrArg (g K₁ ≫ ·) (toAmbient_system ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁)
  · rw [← cancel_mono U.ι, hv]
    apply hv₀u
    intro K
    simp only [g₂]
    rw [← hv' (c K), Category.assoc, Category.assoc, proj_toAmbient]

end VasiuICM.FiniteLevel.InducedQuotient

