import RequestProject.Conditional.Va3InducedLimit
import RequestProject.Conditional.Va3FullModelClopenPiece
import RequestProject.Conditional.LevelProjectionProEtale
import RequestProject.Conditional.Va3TranslatesTopology

/-!
# The full model of `(G₁,X₁)` inside that of `(G₂,X₂)` (Va3 6.2.3, direction 1)

Source: Va3, Lemma 6.2.3 (`Va2.tex` l. 4710): for an injective map `(G₁,X₁,H₁) → (G₂,X₂,H₂)` with
`G₁^der = G₂^der`, "the Zariski closure of `Sh_{H₁}(G₁,X₁)` in `Sh_p(G₂,X₂,H₂)` is the integral
canonical model `Sh_p(G₁,X₁,H₁)`. Obviously it has the EP."

`FullPrimeToPSourceConclusion.inducedFullModel`: from a full model `C` for `Γ = G₂(𝔸_f^{(p)})`, a
closed open piece `U` stable under `ϕ(Γ₁)` (`Γ₁ = G₁(𝔸_f^{(p)})`), and the inputs below, `U` with
the `Γ₁`-action and its induced finite-level models is a full model for `Γ₁`. Here, unlike
`clopenPiece`, `U` need not be stable under all of `Γ`.

Inputs not proved in the repository (all are facts about Shimura varieties used in the paper):
* `hgood`: for each level `K₁` some level `K₂ ⊇ ϕ(K₁)` is good, i.e. every element of `K₂` moving a
  point of `U` into `U` acts on `U` as an element of `ϕ(K₁)`: the finite-level content of Va3 3.2.14
  / [De1, 1.15] (open item OPEN-1 of roadmap step 5);
* `hclosed`, `hsep`: the union of the `K₂`-translates of `U` is closed, and `U` is the intersection
  of these unions over `K₂` (continuity of the action of `G₂(𝔸_f^{(p)})`).
The generic identification with `Sh(G₁,X₁)` (Va3 3.2.15, OPEN-2) is not part of this file.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.ClopenQuotient VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
  (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
  (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
    IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup)
  (hclosed : ∀ K₂ : CompactOpenSubgroup Γ,
    IsClosed ((translates C.action U K₂.toSubgroup : C.model.Opens) : Set C.model))

/-- The induced finite-level system of `U`. -/
abbrev inducedLevels :=
  inducedSystem C.action ϕ U hU C.levels C.baseLevel base₁ hbase hgood hclosed

theorem inducedLevels_tower :
    IsSmoothLevelTower (inducedLevels C ϕ U hU base₁ hbase hgood hclosed) base₁ :=
  inducedSystem_isSmoothLevelTower C.action ϕ U hU C.levels C.baseLevel base₁ hbase hgood
    hclosed C.smoothTower (fun _ hK => (C.levelPresentation hK).surjective)

theorem inducedLevels_isLimit (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (hsep : ∀ x : C.model, x ∉ (U : Set C.model) → ∃ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ C.baseLevel.toSubgroup ∧
        x ∉ ((translates C.action U K₂.toSubgroup : C.model.Opens) : Set C.model)) :
    IsLimitOfLevels (inducedLevels C ϕ U hU base₁ hbase hgood hclosed) :=
  fun _ g hg => inducedSystem_isLimit C.action ϕ U hU C.levels C.baseLevel base₁ hbase hgood
    hclosed hϕ hprop C.isLimitOfLevels (fun _ hK => (C.levelPresentation hK).surjective) hbase'
    hsep g hg

/-- **Va3 6.2.3, direction 1: the full model of `(G₁,X₁)`.** -/
def inducedFullModel (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (hsep : ∀ x : C.model, x ∉ (U : Set C.model) → ∃ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ C.baseLevel.toSubgroup ∧
        x ∉ ((translates C.action U K₂.toSubgroup : C.model.Opens) : Set C.model))
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) :
    FullPrimeToPSourceConclusion Γ₁ T where
  model := U
  structureMorphism := U.ι ≫ C.structureMorphism
  generic := genericFibre (U.ι ≫ C.structureMorphism)
  genericStruct := genericFibreStruct (U.ι ≫ C.structureMorphism)
  genericIso := Iso.refl _
  core :=
    { flat := by haveI := C.core.flat; infer_instance
      surjective := hsurj
      quasiCompact := by
        have := C.core.quasiCompact
        have := isClosedImmersion_U C U hUc
        infer_instance
      genericIso_over := by simp
      extensionProperty :=
        C.core.extensionProperty.of_isClosed_opens genericDense U hUc }
  action := restrictActionVia C.action ϕ U hU
  genericAction := (HeckeICM.genericAut _).comp (restrictActionVia C.action ϕ U hU)
  genericIso_equivariant γ := by
    simp [HeckeICM.genericAut_toHom]
  levels := inducedLevels C ϕ U hU base₁ hbase hgood hclosed
  baseLevel := base₁
  smoothTower := inducedLevels_tower C ϕ U hU base₁ hbase hgood hclosed
  levelPresentation hK :=
    finiteTransitionPresentation_proj_of_le _ (inducedLevels_tower C ϕ U hU base₁ hbase hgood hclosed)
      (inducedLevels_isLimit C ϕ U hU base₁ hbase hgood hclosed hϕ hprop hbase' hsep) hK
  isLimitOfLevels := inducedLevels_isLimit C ϕ U hU base₁ hbase hgood hclosed hϕ hprop hbase' hsep

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

/-! ## Without the topological inputs

`hclosed` and `hsep` are theorems (`FiniteLevel.isClosed_translates`,
`FiniteLevel.exists_not_mem_translates`): they follow from `M = lim M/K` with finite transitions and
quasi-compact levels. -/

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

theorem isClosed_translates_model (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (K₂ : CompactOpenSubgroup Γ) :
    IsClosed ((translates C.action U K₂.toSubgroup : C.model.Opens) : Set C.model) :=
  FiniteLevel.isClosed_translates C.levels C.smoothTower C.isLimitOfLevels U hUc K₂

theorem exists_not_mem_translates_model (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (x : C.model) (hx : x ∉ (U : Set C.model)) :
    ∃ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup ∧
      x ∉ ((translates C.action U K₂.toSubgroup : C.model.Opens) : Set C.model) :=
  FiniteLevel.exists_not_mem_translates C.levels C.smoothTower C.isLimitOfLevels U hUc x hx

/-- **Va3 6.2.3, direction 1: the full model of `(G₁,X₁)`**, with only the Shimura-side input
`hgood` (finite-level content of Va3 3.2.14). -/
def inducedFullModel' (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup)
    (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) :
    FullPrimeToPSourceConclusion Γ₁ T :=
  inducedFullModel C ϕ U hUc hU base₁ hbase hgood (isClosed_translates_model C U hUc) hϕ hprop
    hbase' (exists_not_mem_translates_model C U hUc) genericDense hsurj

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
