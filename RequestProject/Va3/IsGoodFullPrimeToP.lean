import RequestProject.Va3.IsGoodFullModel
import RequestProject.Conditional.Va3InducedFullModel
import RequestProject.Bridge.StacksSmoothNormal

/-!
# `IsGood` for the full prime-to-`p` model (Va3 3.2.15 / 6.2.3, direction 1)

For the full model `C` of `(G₂,X₂)` over a discrete valuation ring `O` (Va3 3.2.3), a closed open
piece `U` stable under `ϕ(Γ₁)`, and a level `K₂ ≤ H₀` containing `ϕ(K₁)`, the level `K₂` is good for
`K₁` as soon as the generic fibres are identified with Shimura varieties, in the form of
`isGood_fullModel_of_shimura`: (L6'') a quotient on sections `q' : T ⟶ Z` for a `K₁`-action on
`T`, (L2) an open immersion `T ⟶ U` intertwining the actions and containing the generic fibre of
`U`, and (L1 with Va3 3.2.15 over `E(G,X)`) an open immersion `Z ⟶ V` containing the generic fibre
of the image piece `V ⊆ M/K₂`.

Everything else is proved from the fields of `C`: `M = lim M/K`, finite transitions and
smoothness below `H₀` (so the level `M/K₂` is flat and normal, Stacks 056S and 0567 through
`Bridge/StacksSmoothNormal.lean`), flatness of `M`, surjectivity of the projections, and the
closedness of the translates of `U`.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.ClopenQuotient VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [TotallyDisconnectedSpace Γ₁] {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

/-- The levels of the full model below `H₀` are normal. -/
theorem isNormalScheme_level {K : CompactOpenSubgroup Γ} (hK : K.toSubgroup ≤ C.baseLevel.toSubgroup) :
    IsNormalScheme (C.levels K).Q := fun y =>
  StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr O (C.levels K).structMor
    (C.smoothTower.smooth hK) y

/-- **`IsGood` for the full model from the Shimura generic fibres** (Va3 3.2.15 / 6.2.3, direction 1,
at one level `K₂ ≤ H₀`). The inputs are only the generic-fibre data (L6''), (L2), (L1 + 3.2.15);
`π` is a uniformiser of `O`. -/
theorem isGood_of_shimura (ϕ : Γ₁ →* Γ) (hϕ : Continuous ϕ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ)
    (hK₂ : K₂.toSubgroup ≤ C.baseLevel.toSubgroup) (hK : K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup)
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    {Tη Z : Scheme.{0}} (σ' : K₁.toSubgroup → (Tη ⟶ Tη)) (q' : Tη ⟶ Z) (hq' : ∀ k, σ' k ≫ q' = q')
    (hinv' : ∀ (P : Z.Opens) (b : Γ(Tη, q' ⁻¹ᵁ P)),
      (∀ k, InvarianceTransfer.secMap σ' q' hq' k P b = b) → ∃ a, q'.app P a = b)
    (hX : Tη ⟶ (U : Scheme)) [IsOpenImmersion hX]
    (j : Z ⟶ (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient : Scheme)) [IsOpenImmersion j]
    (hcomm : q' ≫ j = hX ≫ qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
      (C.levels K₂).isQuotient)
    (hσ : ∀ k, σ' k ≫ hX =
      hX ≫ GeometricLevelQuotient.τ (restrictActionVia C.action ϕ U hU) K₁.toSubgroup k)
    (hrange : qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
      (C.levels K₂).isQuotient ⁻¹ᵁ j.opensRange ≤ hX.opensRange)
    (hη : ((V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
        (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
        (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ
          (baseScheme O).basicOpen π ≤ j.opensRange) :
    IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup := by
  haveI : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  haveI : Flat C.structureMorphism := C.core.flat
  haveI : Smooth (C.levels K₂).structMor := C.smoothTower.smooth hK₂
  haveI : Flat (C.levels K₂).structMor := inferInstance
  haveI : CompactSpace K₁.toSubgroup := isCompact_iff_compactSpace.1 K₁.isCompact'
  exact isGood_fullModel_of_shimura C.levels ϕ U hU K₁.toSubgroup K₂ hK
    (isClosed_translates_model C U hUc K₂) hUc C.isLimitOfLevels
    (fun _ _ h h' => C.smoothTower.finite h (h'.trans hK₂)) π hπ
    (isNormalScheme_level C hK₂) ((C.levelPresentation hK₂).surjective).surj
    (hϕ.comp continuous_subtypeVal) σ' q' hq' hinv' hX j hcomm hσ hrange hη

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
