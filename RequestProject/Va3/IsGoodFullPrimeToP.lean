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

/-- **Regularity of one level** `M/K₂` used by the route to `IsGood`: reduced, `π`-normal on affine
opens for every regular `π` of `O` (what normality and flatness over `O` give), finite
transitions below `K₂`, surjective projection. Proved below `H₀` (`levelRegular_of_le`); above `H₀`
it holds in the paper because `M/K₂` is a finite quotient of a smooth level, and is then an input. -/
structure LevelRegular (K₂ : CompactOpenSubgroup Γ) : Prop where
  reduced : IsReduced (C.levels K₂).Q
  piNormal : ∀ π : Γ(baseScheme O, ⊤), IsRegular π → FlatTorsion.PiNormal (C.levels K₂).structMor π
  finite : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (C.levels.transition h)
  surj : Function.Surjective (C.levels K₂).proj

/-- Below `H₀` every level is regular in this sense. -/
theorem levelRegular_of_le {K₂ : CompactOpenSubgroup Γ}
    (hK₂ : K₂.toSubgroup ≤ C.baseLevel.toSubgroup) : LevelRegular C K₂ where
  reduced := FlatTorsion.isReduced_of_isNormalScheme (isNormalScheme_level C hK₂)
  piNormal π hπ := by
    haveI : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
    haveI : Smooth (C.levels K₂).structMor := C.smoothTower.smooth hK₂
    exact FlatTorsion.piNormal_of_normal_flat _ π hπ (isNormalScheme_level C hK₂)
  finite _ _ h h' := C.smoothTower.finite h (h'.trans hK₂)
  surj := ((C.levelPresentation hK₂).surjective).surj

/-- **`IsGood` for the full model from the Shimura generic fibres** (Va3 3.2.15 / 6.2.3, direction 1,
at one level `K₂ ≤ H₀`). The inputs are only the generic-fibre data (L6''), (L2), (L1 + 3.2.15);
`π` is a uniformiser of `O`. -/
theorem isGood_of_shimura (ϕ : Γ₁ →* Γ) (hϕ : Continuous ϕ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ)
    (hreg : LevelRegular C K₂) (hK : K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup)
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    {Tη Z : Scheme.{0}} (σ' : K₁.toSubgroup → (Tη ⟶ Tη)) (q' : Tη ⟶ Z) (hq' : ∀ k, σ' k ≫ q' = q')
    (hinv' : ∀ (P : Z.Opens), IsAffineOpen P → ∀ (b : Γ(Tη, q' ⁻¹ᵁ P)),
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
  haveI : IsReduced (C.levels K₂).Q := hreg.reduced
  haveI : CompactSpace K₁.toSubgroup := isCompact_iff_compactSpace.1 K₁.isCompact'
  exact isGood_fullModel_of_shimura C.levels ϕ U hU K₁.toSubgroup K₂ hK
    (isClosed_translates_model C U hUc K₂) hUc C.isLimitOfLevels
    hreg.finite π hπ (hreg.piNormal π hπ) hreg.surj
    (hϕ.comp continuous_subtypeVal) σ' q' hq' hinv' hX j hcomm hσ hrange hη

/-- **The generic-fibre data at a pair of levels** (inputs (L6''), (L2), (L1) with Va3 3.2.15 over
`E(G,X)`), as used by `isGood_of_shimura`. For the Shimura situation: `Tη = Sh(G₁,X₁)` at infinite
level with its `K₁`-action, `Z = Sh_{K₁}(G₁,X₁)`, `hX` the identification of `Tη` with the generic
fibre of `U`, and `j` the map `Sh_{K₁}(G₁,X₁) → Sh_{K₂}(G₂,X₂)_{E} = (M/K₂)_E` onto the generic fibre of
the image piece. -/
structure ShimuraGenericData (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) (π : Γ(baseScheme O, ⊤)) where
  /-- The infinite-level generic Shimura variety of `G₁`. -/
  Tη : Scheme.{0}
  /-- The level-`K₁` generic Shimura variety of `G₁`. -/
  Z : Scheme.{0}
  /-- The action of `K₁` on `Tη`. -/
  σ' : K₁.toSubgroup → (Tη ⟶ Tη)
  /-- The level map. -/
  q' : Tη ⟶ Z
  hq' : ∀ k, σ' k ≫ q' = q'
  /-- (L6'') The level-`K₁` variety is the quotient on sections. -/
  hinv' : ∀ (P : Z.Opens), IsAffineOpen P → ∀ (b : Γ(Tη, q' ⁻¹ᵁ P)),
    (∀ k, InvarianceTransfer.secMap σ' q' hq' k P b = b) → ∃ a, q'.app P a = b
  /-- (L2) The identification with the generic fibre of `U`. -/
  hX : Tη ⟶ (U : Scheme)
  [hX_open : IsOpenImmersion hX]
  /-- (L1 + 3.2.15) The map to the image piece of `M/K₂`. -/
  j : Z ⟶ (V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
    (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
    (C.levels K₂).isQuotient : Scheme)
  [j_open : IsOpenImmersion j]
  hcomm : q' ≫ j = hX ≫ qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
    (C.levels K₂).isQuotient
  hσ : ∀ k, σ' k ≫ hX =
    hX ≫ GeometricLevelQuotient.τ (restrictActionVia C.action ϕ U hU) K₁.toSubgroup k
  hrange : qU C.action U K₂.toSubgroup (isClosed_translates_model C U hUc K₂)
    (C.levels K₂).isQuotient ⁻¹ᵁ j.opensRange ≤ hX.opensRange
  hη : ((V C.action K₂.toSubgroup (translates C.action U K₂.toSubgroup)
      (isClosed_translates_model C U hUc K₂) (translates_stable C.action U K₂.toSubgroup)
      (C.levels K₂).isQuotient).ι ≫ (C.levels K₂).structMor) ⁻¹ᵁ
        (baseScheme O).basicOpen π ≤ j.opensRange

/-- **The goodness input of Va3 6.2.3, direction 1, from the generic-fibre data.** If for every
level `K₁` there is a level `K₂` containing `ϕ(K₁)`, regular in the sense of `LevelRegular`, at which
the generic-fibre data exist, then every `K₁` has a good level. For `ϕ(K₁) ⊆ H₀` the level `K₂` can
be taken below `H₀` ([De1, 1.15]: `K₂` may be chosen inside any given compact open containing
`ϕ(K₁)`), and then `LevelRegular` is `levelRegular_of_le`; for larger `K₁` it is an input. -/
theorem hgood_of_shimura (ϕ : Γ₁ →* Γ) (hϕ : Continuous ϕ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    (hdata : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      LevelRegular C K₂ ∧ K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup ∧
      Nonempty (ShimuraGenericData C ϕ U hUc hU K₁ K₂ π)) :
    ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup := by
  intro K₁
  obtain ⟨K₂, hK₂, hK, ⟨d⟩⟩ := hdata K₁
  haveI := d.hX_open
  haveI := d.j_open
  exact ⟨K₂, isGood_of_shimura C ϕ hϕ U hUc hU K₁ K₂ hK₂ hK π hπ d.σ' d.q' d.hq' d.hinv' d.hX d.j
    d.hcomm d.hσ d.hrange d.hη⟩

/-- **Va3 Lemma 6.2.3, direction 1, with goodness from the Shimura generic fibres.** The full model
of `(G₁,X₁)` inside the full model `C` of `(G₂,X₂)`: the closed open piece `U`, with the
`Γ₁`-action and the induced levels, is a full model for `Γ₁`. Inputs: the generic-fibre data at
each level (`hdata`), and the hypotheses of `inducedFullModel'` other than goodness. -/
def inducedFullModel_of_shimura (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    (hdata : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      LevelRegular C K₂ ∧ K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup ∧
      Nonempty (ShimuraGenericData C ϕ U hUc hU K₁ K₂ π))
    (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) :
    FullPrimeToPSourceConclusion Γ₁ T :=
  inducedFullModel' C ϕ U hUc hU base₁ hbase (hgood_of_shimura C ϕ hϕ U hUc hU π hπ hdata) hϕ hprop
    hbase' genericDense hsurj

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
