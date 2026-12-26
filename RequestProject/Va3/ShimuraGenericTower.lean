import RequestProject.Va3.IsGoodFullPrimeToP
import RequestProject.Va3.TowerInvariants
import RequestProject.Va3.GenericLocus
import RequestProject.Conditional.Va3NormalFlatClopenExtensionFromInputs

/-!
# The generic-fibre data from the generic tower of `G₁`

`ShimuraGenericData.ofTower` builds the generic-fibre data of Va3 6.2.3, direction 1, from a tower
`Sh(G₁) = lim Sh_K(G₁)` with finite transitions, given as a `FiniteLevelSystem` with a limit. Input
(L6'') is then a theorem (`TowerInvariants.exists_app_of_invariant`); what is left are (L2) (`hX`,
`hσ`, `hrange`) and (L1 with 3.2.15) (`j`, `hcomm`, `hη`).
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.ClopenQuotient VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [TotallyDisconnectedSpace Γ₁] {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

/-- **The generic-fibre data from the generic tower of `G₁`.** `D₁` is the tower of the generic
Shimura varieties `Sh_K(G₁)` with limit `M₁ = Sh(G₁)` and finite transitions; `hX` identifies `M₁`
with an open of `U` containing its generic fibre (L2), and `j` maps `Sh_{K₁}(G₁)` onto an open of the
image piece `V ⊆ M/K₂` containing its generic fibre (L1 with 3.2.15). -/
def ShimuraGenericData.ofTower (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) (π : Γ(baseScheme O, ⊤))
    {S₁ M₁ : Scheme.{0}} {f₁ : M₁ ⟶ S₁} {ρ₁ : HeckeAction Γ₁ f₁} (D₁ : FiniteLevelSystem ρ₁)
    (hlim₁ : IsLimitOfAllLevels D₁)
    (hfin₁ : ∀ ⦃H H' : CompactOpenSubgroup Γ₁⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D₁.transition h))
    (hX : M₁ ⟶ (U : Scheme)) [IsOpenImmersion hX]
    (j : (D₁ K₁).Q ⟶ (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient : Scheme)) [IsOpenImmersion j]
    (hcomm : (D₁ K₁).proj ≫ j = hX ≫ qU C.action U K₂.toSubgroup
      (isClosed_translates_model C U hUc K₂) (C.levels K₂).isQuotient)
    (hσ : ∀ k, TowerInvariants.σT (ρ := ρ₁) K₁ k ≫ hX =
      hX ≫ GeometricLevelQuotient.τ (restrictActionVia C.action ϕ U hU) K₁.toSubgroup k)
    (hrange : qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
      (C.levels K₂).isQuotient ⁻¹ᵁ j.opensRange ≤ hX.opensRange)
    (hη : ((V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ
          (baseScheme O).basicOpen π ≤ j.opensRange) :
    ShimuraGenericData C ϕ U hUc hU K₁ K₂ π where
  Tη := M₁
  Z := (D₁ K₁).Q
  σ' := TowerInvariants.σT K₁
  q' := (D₁ K₁).proj
  hq' := TowerInvariants.proj_invariantT D₁ K₁
  hinv' := fun P hP b hb => TowerInvariants.exists_app_of_invariant D₁ hlim₁ hfin₁ K₁ P hP b hb
  hX := hX
  j := j
  hcomm := hcomm
  hσ := hσ
  hrange := hrange
  hη := hη

/-- **The generic-fibre data from the generic tower and the two generic-fibre identifications.**
Same as `ofTower`, with the two range conditions derived: they follow when `hX` covers the generic
fibre of `U` (L2: `U_E` is the image of `Sh(G₁)`) and `j` lands in the generic fibre of `V` (L1: `j`
is an open immersion of `Sh_{K₁}(G₁)` into `(M/K₂)_E`), given that `M → M/K₂` is surjective. -/
def ShimuraGenericData.ofTowerGeneric (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) (π : Γ(baseScheme O, ⊤))
    (hs : Function.Surjective (C.levels K₂).proj)
    {S₁ M₁ : Scheme.{0}} {f₁ : M₁ ⟶ S₁} {ρ₁ : HeckeAction Γ₁ f₁} (D₁ : FiniteLevelSystem ρ₁)
    (hlim₁ : IsLimitOfAllLevels D₁)
    (hfin₁ : ∀ ⦃H H' : CompactOpenSubgroup Γ₁⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D₁.transition h))
    (hX : M₁ ⟶ (U : Scheme)) [IsOpenImmersion hX]
    (j : (D₁ K₁).Q ⟶ (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient : Scheme)) [IsOpenImmersion j]
    (hcomm : (D₁ K₁).proj ≫ j = hX ≫ qU C.action U K₂.toSubgroup
      (isClosed_translates_model C U hUc K₂) (C.levels K₂).isQuotient)
    (hσ : ∀ k, TowerInvariants.σT (ρ := ρ₁) K₁ k ≫ hX =
      hX ≫ GeometricLevelQuotient.τ (restrictActionVia C.action ϕ U hU) K₁.toSubgroup k)
    (hXη : (U.ι ≫ C.structureMorphism) ⁻¹ᵁ (baseScheme O).basicOpen π ≤ hX.opensRange)
    (hjη : j.opensRange ≤ ((V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ
          (baseScheme O).basicOpen π) :
    ShimuraGenericData C ϕ U hUc hU K₁ K₂ π :=
  have hc : qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
      (C.levels K₂).isQuotient ≫ (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor = U.ι ≫ C.structureMorphism := by
    rw [← Category.assoc, qU_ι, Category.assoc, FiniteLevelQuotient.proj_structMor]
  have hgen : ∀ u, qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
      (C.levels K₂).isQuotient u ∈ ((V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ (baseScheme O).basicOpen π →
      u ∈ hX.opensRange := fun u hu => hXη (by
    change (U.ι ≫ C.structureMorphism) u ∈ (baseScheme O).basicOpen π
    rw [← hc, Scheme.Hom.comp_apply]; exact hu)
  ShimuraGenericData.ofTower C ϕ U hUc hU K₁ K₂ π D₁ hlim₁ hfin₁ hX j hcomm hσ
    (fun u hu => hgen u (hjη hu))
    (fun x hx => by
      obtain ⟨u, rfl⟩ := qU_surjective C.action U K₂.toSubgroup
        (isClosed_translates_model C U hUc K₂) (C.levels K₂).isQuotient hs x
      obtain ⟨m, hm⟩ := hgen u hx
      refine ⟨(D₁ K₁).proj m, ?_⟩
      rw [← hm, ← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply])

/-- **The generic-fibre data from the generic tower and an open immersion into the generic fibre
of the level.** The map `j` is no longer an input: it is the lift through `V ⊆ M/K₂` of an open
immersion `g : Sh_{K₁}(G₁) → (M/K₂)_E` (L1 with 3.2.15 generic), whose image lies in `V`. It lands in
the generic locus because it factors through the generic fibre. -/
def ShimuraGenericData.ofTowerOpen (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) (π : Γ(baseScheme O, ⊤))
    (hπ : π ≠ 0) (hs : Function.Surjective (C.levels K₂).proj)
    {S₁ M₁ : Scheme.{0}} {f₁ : M₁ ⟶ S₁} {ρ₁ : HeckeAction Γ₁ f₁} (D₁ : FiniteLevelSystem ρ₁)
    (hlim₁ : IsLimitOfAllLevels D₁)
    (hfin₁ : ∀ ⦃H H' : CompactOpenSubgroup Γ₁⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D₁.transition h))
    (hX : M₁ ⟶ (U : Scheme)) [IsOpenImmersion hX]
    (hσ : ∀ k, TowerInvariants.σT (ρ := ρ₁) K₁ k ≫ hX =
      hX ≫ GeometricLevelQuotient.τ (restrictActionVia C.action ϕ U hU) K₁.toSubgroup k)
    (hXη : (U.ι ≫ C.structureMorphism) ⁻¹ᵁ (baseScheme O).basicOpen π ≤ hX.opensRange)
    (g : (D₁ K₁).Q ⟶ genericFibre (C.levels K₂).structMor) [IsOpenImmersion g]
    (hV : Set.range (g ≫ genericFibreProj (C.levels K₂).structMor).base ⊆
      Set.range (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι.base)
    (hg : (D₁ K₁).proj ≫ g ≫ genericFibreProj (C.levels K₂).structMor =
      hX ≫ U.ι ≫ (C.levels K₂).proj) :
    ShimuraGenericData C ϕ U hUc hU K₁ K₂ π :=
  haveI : IsOpenImmersion (genericInclusion O) := genericInclusion_isOpenImmersion O
  haveI : IsOpenImmersion (genericFibreProj (C.levels K₂).structMor) := by
    show IsOpenImmersion (pullback.fst _ (genericInclusion O)); infer_instance
  let Vo := V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
    (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
    (C.levels K₂).isQuotient
  let j : (D₁ K₁).Q ⟶ (Vo : Scheme) :=
    IsOpenImmersion.lift Vo.ι (g ≫ genericFibreProj (C.levels K₂).structMor) hV
  have hj : j ≫ Vo.ι = g ≫ genericFibreProj (C.levels K₂).structMor := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (j ≫ Vo.ι) := by rw [hj]; infer_instance
  haveI : IsOpenImmersion j := IsOpenImmersion.of_comp j Vo.ι
  ShimuraGenericData.ofTowerGeneric C ϕ U hUc hU K₁ K₂ π hs D₁ hlim₁ hfin₁ hX j
    (by
      rw [← cancel_mono Vo.ι, Category.assoc, hj, hg, Category.assoc, qU_ι])
    hσ hXη
    (by
      rintro _ ⟨z, rfl⟩
      have hm : j ≫ Vo.ι ≫ (C.levels K₂).structMor =
          g ≫ pullback.snd (C.levels K₂).structMor (genericInclusion O) ≫ genericInclusion O := by
        rw [← Category.assoc, hj, Category.assoc, genericFibreProj]
        exact congrArg (g ≫ ·) pullback.condition
      change (j ≫ Vo.ι ≫ (C.levels K₂).structMor) z ∈ (baseScheme O).basicOpen π
      rw [hm, Scheme.Hom.comp_apply]
      exact range_genericInclusion_le_basicOpen O π hπ ⟨_, rfl⟩)

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
