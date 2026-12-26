import RequestProject.Va3.ClosedPieceFullModel

/-!
# The generic identification of the closed piece is compatible with the levels (OPEN-9)

`genericIso_level`: under `𝓜_L ≅ N = Sh(G₁,X₁)/H_{1,p}`, the projection `N → Sh_{K₁}(G₁)` followed by
`jV : Sh_{K₁}(G₁) → V K₁` is the projection `𝓜_L → 𝓜 → V K₁`; and `range_jV`: `jV` is an open immersion
onto the generic part of `V K₁`. So `Sh_{K₁}(G₁)` is the generic fibre of the level `V K₁ = 𝓜/K₁`,
compatibly with the projections.
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPieceModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPiece

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} {C : FullPrimeToPSourceConclusion Γ T}
  {ϕ : Γ₁ →* Γ} {N : Scheme.{0}} {sN : N ⟶ genericBase O} {ρN : HeckeAction Γ₁ sN}
  {DN : FiniteLevelSystem ρN} {ψ : N ⟶ C.model} (I : Inputs C ϕ DN ψ)
  {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
  (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂)

include I

/-- **Compatibility of `𝓜_L ≅ N` with the levels.** -/
theorem genericIso_level :
    (genericIso I).hom ≫ (DN K₁).proj ≫ jV I E =
      genericFibreProj (structureMorphism C ψ) ≫ q I E := by
  rw [← cancel_epi (genericIso I).inv]
  change liftη I ≫ θ I ≫ _ = liftη I ≫ _
  rw [reassoc_of% (liftη_θ I), proj_jV, liftη_proj_assoc]

/-- **`jV` is onto the generic part of `V K₁`.** -/
theorem range_jV :
    Set.range (jV I E).base = ((V I E).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ
      (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change ((V I E).ι ≫ (C.levels K₂).structMor).base ((jV I E).base x) ∈
      (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ)
    rw [← mem_range_gi_iff I.irreducible]
    have e := congrArg (fun φ : (DN K₁).Q ⟶ baseScheme O => φ.base x)
      (show jV I E ≫ (V I E).ι ≫ (C.levels K₂).structMor =
          E.j ≫ genericFibreStruct (C.levels K₂).structMor ≫ genericInclusion O by
        rw [jV_ι_assoc, genericFibre_condition])
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [e]; exact ⟨_, rfl⟩
  · exact generic_le_range_jV I E

/-- The embedding of a level of `N` lies over the generic point. -/
theorem j_struct : E.j ≫ genericFibreStruct (C.levels K₂).structMor = (DN K₁).structMor := by
  apply (DN K₁).isQuotient.hom_ext
  rw [FiniteLevelQuotient.proj_structMor]
  have := genericInclusion_isOpenImmersion O
  refine (cancel_mono (genericInclusion O)).1 ?_
  rw [Category.assoc, Category.assoc, ← genericFibre_condition, reassoc_of% E.fac,
    FiniteLevelQuotient.proj_structMor]
  exact I.liesOver

/-- **The generic fibre of the level `V K₁` is `Sh_{K₁}(G₁)`** (Va3 3.2.3 1) for the closed piece). -/
def levelGenericIso : genericFibre ((V I E).ι ≫ (C.levels K₂).structMor) ≅ (DN K₁).Q :=
  haveI := isOpenImmersion_genericFibreProj ((V I E).ι ≫ (C.levels K₂).structMor)
  IsOpenImmersion.isoOfRangeEq (genericFibreProj _) (jV I E) (by
    rw [genericFibreProj_range_eq_preimage, range_jV I E]
    ext v
    exact mem_range_gi_iff I.irreducible _)

@[reassoc (attr := simp)] theorem levelGenericIso_hom_jV :
    (levelGenericIso I E).hom ≫ jV I E = genericFibreProj _ := by
  have := isOpenImmersion_genericFibreProj ((V I E).ι ≫ (C.levels K₂).structMor)
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The identification is over `L`. -/
theorem levelGenericIso_over :
    (levelGenericIso I E).hom ≫ (DN K₁).structMor =
      genericFibreStruct ((V I E).ι ≫ (C.levels K₂).structMor) := by
  have := genericInclusion_isOpenImmersion O
  refine (cancel_mono (genericInclusion O)).1 ?_
  rw [Category.assoc, ← j_struct I E, Category.assoc, ← genericFibre_condition, ← genericFibre_condition,
    ← jV_ι_assoc, levelGenericIso_hom_jV_assoc]

end VasiuICM.Va3.ClosedPieceModel
