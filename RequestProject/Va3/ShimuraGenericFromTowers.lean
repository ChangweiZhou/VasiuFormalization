import RequestProject.Va3.GenericFibreLink

/-!
# The generic-fibre data from the two towers (T2, T4)

`ShimuraGenericData.ofTowers` builds the generic-fibre data of Va3 6.2.3, direction 1, from:
* the prime-to-`p` tower `P₁` of `G₁` (T2), which gives (L6'');
* (T4) an open immersion `ψ : Sh(G₁)/H_{1,p} → M` into the full model of `G₂`, `ϕ`-equivariant, with image
  in `U` and containing the generic fibre of `U` (Va3 6.2.3: `U` is the closure of the image of `Sh(G₁)`);
* an open immersion `g : Sh_{K₁}(G₁) → (M/K₂)_E` (from `remark3215_generic_primeToP` and (T3) through
  `GenericFibreLink.levelMap`) compatible with `ψ` and the projections.
The maps `hX`, `j` and the conditions `hσ`, `hrange`, `hη`, `hcomm` are derived.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.ClopenQuotient VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [TotallyDisconnectedSpace Γ₁] {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

/-- **The generic-fibre data from the towers.** -/
def ShimuraGenericData.ofTowers (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) (π : Γ(baseScheme O, ⊤))
    (hπ : π ≠ 0) (hs : Function.Surjective (C.levels K₂).proj)
    {S₁ M₁ : Scheme.{0}} {f₁ : M₁ ⟶ S₁} {ρ₁ : HeckeAction Γ₁ f₁} (D₁ : FiniteLevelSystem ρ₁)
    (hlim₁ : IsLimitOfAllLevels D₁)
    (hfin₁ : ∀ ⦃H H' : CompactOpenSubgroup Γ₁⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D₁.transition h))
    (hs₁ : Function.Surjective (D₁ K₁).proj)
    (ψ : M₁ ⟶ C.model) [IsOpenImmersion ψ] (hψU : Set.range ψ.base ⊆ (U : Set C.model))
    (hψσ : ∀ γ : Γ₁, (ρ₁ γ).toHom ≫ ψ = ψ ≫ (C.action (ϕ γ)).toHom)
    (hψη : ∀ x ∈ (U : Set C.model), C.structureMorphism x ∈ (baseScheme O).basicOpen π →
      x ∈ Set.range ψ.base)
    (g : (D₁ K₁).Q ⟶ genericFibre (C.levels K₂).structMor) [IsOpenImmersion g]
    (hg : (D₁ K₁).proj ≫ g ≫ genericFibreProj (C.levels K₂).structMor = ψ ≫ (C.levels K₂).proj) :
    ShimuraGenericData C ϕ U hUc hU K₁ K₂ π :=
  have hUr : Set.range ψ.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hψU
  let hX : M₁ ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι ψ hUr
  have hXι : hX ≫ U.ι = ψ := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (hX ≫ U.ι) := by rw [hXι]; infer_instance
  haveI : IsOpenImmersion hX := IsOpenImmersion.of_comp hX U.ι
  ShimuraGenericData.ofTowerOpen C ϕ U hUc hU K₁ K₂ π hπ hs D₁ hlim₁ hfin₁ hX
    (fun k => by
      rw [← cancel_mono U.ι, Category.assoc, hXι, Category.assoc,
        GeometricLevelQuotient.τ, restrictActionVia_ι, ← Category.assoc, hXι]
      exact hψσ k.1)
    (by
      intro x hx
      obtain ⟨m, hm⟩ := hψη (U.ι x) x.2 (by
        change (U.ι ≫ C.structureMorphism) x ∈ _; exact hx)
      refine ⟨m, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hXι, hm])
    g
    (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨m, rfl⟩ := hs₁ z
      have h1 : (g ≫ genericFibreProj (C.levels K₂).structMor) ((D₁ K₁).proj m) =
          (C.levels K₂).proj (U.ι (hX m)) := by
        have := congrArg (fun φ : M₁ ⟶ (C.levels K₂).Q => φ m) hg
        rw [← hXι] at this
        exact this
      rw [h1, ← Scheme.Hom.comp_apply, ← qU_ι C.action U K₂.toSubgroup
        (isClosed_translates_model C U hUc K₂) (C.levels K₂).isQuotient]
      exact ⟨_, rfl⟩)
    (by rw [hg, ← hXι, Category.assoc])

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
