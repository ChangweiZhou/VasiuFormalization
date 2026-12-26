import RequestProject.Conditional.Va3InducedLevelTransition

/-!
# The induced finite-level system of a closed open piece (Va3 6.2.3, direction 1)

Given the finite-level system of the model `M` of `(G₂,X₂)`, a good level `K₂` for each level `K₁` of
`Γ₁ = G₁(𝔸_f^{(p)})` (the finite-level content of Va3 3.2.14, open item OPEN-1) and closed unions of
translates, the quotients `U/K₁` form a finite-level system of `U` for the `Γ₁`-action. Below
`H₁ = base₁` (with `ϕ(H₁) ≤ H₂`) the tower is smooth with finite étale surjective transitions,
because each `U/K₁` is a closed open piece of `M/K₂` and each transition is a restriction of a
transition of `M`.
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
  (D₂ : FiniteLevelSystem ρ) (base₂ : CompactOpenSubgroup Γ) (base₁ : CompactOpenSubgroup Γ₁)
  (hbase : base₁.toSubgroup.map ϕ ≤ base₂.toSubgroup)
  (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
    IsGood ρ ϕ U hU K₁.toSubgroup K₂.toSubgroup)
  (hclosed : ∀ K₂ : CompactOpenSubgroup Γ, IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))

open Classical in
/-- The chosen good level of `G₂` for a level `K₁` of `G₁`, inside `base₂` when `K₁ ≤ base₁`. -/
def chosen (K₁ : CompactOpenSubgroup Γ₁) : CompactOpenSubgroup Γ :=
  if K₁.toSubgroup ≤ base₁.toSubgroup then (hgood K₁).choose.inf base₂ else (hgood K₁).choose

include hbase in
theorem chosen_isGood (K₁ : CompactOpenSubgroup Γ₁) :
    IsGood ρ ϕ U hU K₁.toSubgroup (chosen ρ ϕ U hU base₂ base₁ hgood K₁).toSubgroup := by
  unfold chosen
  split_ifs with h
  · exact IsGood.mono ρ ϕ U hU (hgood K₁).choose_spec (CompactOpenSubgroup.inf_le_left _ _)
      (le_inf (hgood K₁).choose_spec.1 ((Subgroup.map_mono h).trans hbase))
  · exact (hgood K₁).choose_spec

theorem chosen_le (K₁ : CompactOpenSubgroup Γ₁) (h : K₁.toSubgroup ≤ base₁.toSubgroup) :
    (chosen ρ ϕ U hU base₂ base₁ hgood K₁).toSubgroup ≤ base₂.toSubgroup := by
  unfold chosen
  simp only [h, ↓reduceIte]
  exact CompactOpenSubgroup.inf_le_right _ _

/-- **The induced finite-level system of `U`.** -/
def inducedSystem : FiniteLevelSystem (restrictActionVia ρ ϕ U hU) := fun K₁ =>
  inducedLevel ρ ϕ U hU K₁.toSubgroup (chosen ρ ϕ U hU base₂ base₁ hgood K₁).toSubgroup
    (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁) (hclosed _)
    (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).isQuotient

/-- The closed open piece of `M/K₂` carrying `U/K₁`. -/
def systemPiece (K₁ : CompactOpenSubgroup Γ₁) :
    (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).Q.Opens :=
  inducedPiece ρ U _ (hclosed (chosen ρ ϕ U hU base₂ base₁ hgood K₁))
    (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).isQuotient

theorem systemPiece_isOpenImmersion (K₁ : CompactOpenSubgroup Γ₁) :
    IsOpenImmersion (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι := inferInstance

theorem systemPiece_isClosedImmersion (K₁ : CompactOpenSubgroup Γ₁) :
    IsClosedImmersion (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact isClosed_inducedPiece ρ U _ _ _)

@[reassoc] theorem system_proj_ι (K₁ : CompactOpenSubgroup Γ₁) :
    (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).proj ≫
        (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι =
      U.ι ≫ (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).proj :=
  inducedLevel_proj_ι ρ ϕ U hU _ _ _ _ _

theorem system_structMor (K₁ : CompactOpenSubgroup Γ₁) :
    (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).structMor =
      (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι ≫
        (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).structMor := by
  apply (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).isQuotient.hom_ext
  rw [FiniteLevelQuotient.proj_structMor]
  erw [system_proj_ι_assoc ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁]
  rw [FiniteLevelQuotient.proj_structMor]

include hbase in
theorem system_smooth (tower₂ : IsSmoothLevelTower D₂ base₂) {K₁ : CompactOpenSubgroup Γ₁}
    (h : K₁.toSubgroup ≤ base₁.toSubgroup) :
    Smooth (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).structMor ∧
      LocallyOfFiniteType (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).structMor ∧
      QuasiCompact (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).structMor := by
  have hle := chosen_le ρ ϕ U hU base₂ base₁ hgood K₁ h
  have h1 : Smooth (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).structMor := tower₂.smooth hle
  have h2 : LocallyOfFiniteType (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).structMor :=
    tower₂.locallyOfFiniteType hle
  have h3 : QuasiCompact (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁)).structMor :=
    tower₂.quasiCompact hle
  have : IsClosedImmersion (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact isClosed_inducedPiece ρ U _ _ _)
  rw [system_structMor]
  refine ⟨?_, ?_, ?_⟩
  · have : Smooth (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι := inferInstance
    exact MorphismProperty.comp_mem _ _ _ this h1
  · have : LocallyOfFiniteType (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι :=
      inferInstance
    exact MorphismProperty.comp_mem _ _ _ this h2
  · have : QuasiCompact (systemPiece ρ ϕ U hU D₂ base₂ base₁ hgood hclosed K₁).ι := inferInstance
    exact MorphismProperty.comp_mem _ _ _ this h3

section transitions

variable {K₁ K₁' : CompactOpenSubgroup Γ₁} (h : K₁.toSubgroup ≤ K₁'.toSubgroup)

/-- The common smaller level used to compare `U/K₁` and `U/K₁'`. -/
def commonLevel (K₁ K₁' : CompactOpenSubgroup Γ₁) : CompactOpenSubgroup Γ :=
  (chosen ρ ϕ U hU base₂ base₁ hgood K₁).inf (chosen ρ ϕ U hU base₂ base₁ hgood K₁')

include hbase h in
theorem commonLevel_isGood :
    IsGood ρ ϕ U hU K₁.toSubgroup (commonLevel ρ ϕ U hU base₂ base₁ hgood K₁ K₁').toSubgroup :=
  IsGood.mono ρ ϕ U hU (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁)
    (CompactOpenSubgroup.inf_le_left _ _)
    (le_inf (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁).1
      ((Subgroup.map_mono h).trans (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁').1))

/-- `U/K₁`, realized inside `M/(K₂ ∩ K₂')`. -/
def commonQuotient : FiniteLevelQuotient (restrictActionVia ρ ϕ U hU) K₁.toSubgroup :=
  inducedLevel ρ ϕ U hU K₁.toSubgroup (commonLevel ρ ϕ U hU base₂ base₁ hgood K₁ K₁').toSubgroup
    (commonLevel_isGood ρ ϕ U hU base₂ base₁ hbase hgood h) (hclosed _)
    (D₂ (commonLevel ρ ϕ U hU base₂ base₁ hgood K₁ K₁')).isQuotient

/-- The map `U/K₁ → U/K₁'` from the common realization. -/
def commonTransition :
    (commonQuotient ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h).Q ⟶
      (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁').Q :=
  (commonQuotient ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h).isQuotient.desc
    (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁').proj
    ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁').isQuotient.invariant_of_le h)

theorem transition_eq :
    (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition h =
      (FiniteLevelQuotient.comparisonIso
        (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁)
        (commonQuotient ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h)).hom ≫
      commonTransition ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h := by
  apply (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).isQuotient.hom_ext
  rw [FiniteLevelSystem.proj_transition, FiniteLevelQuotient.comparisonIso_hom,
    FiniteLevelQuotient.proj_comparison_assoc, commonTransition,
    IsFiniteLevelQuotient.proj_desc]

include hbase in
theorem transition_finite_etale (tower₂ : IsSmoothLevelTower D₂ base₂)
    (h' : K₁'.toSubgroup ≤ base₁.toSubgroup) :
    IsFinite ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition h) ∧
      Etale ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition h) := by
  have hle : (commonLevel ρ ϕ U hU base₂ base₁ hgood K₁ K₁').toSubgroup ≤
      (chosen ρ ϕ U hU base₂ base₁ hgood K₁').toSubgroup := CompactOpenSubgroup.inf_le_right _ _
  have hb := chosen_le ρ ϕ U hU base₂ base₁ hgood K₁' h'
  have hfin : IsFinite (D₂.transition hle) := tower₂.finite hle hb
  have het : Etale (D₂.transition hle) := tower₂.etale hle hb
  obtain ⟨h1, h2⟩ := inducedLevel_transition_finite_etale ρ ϕ U hU
    (commonLevel_isGood ρ ϕ U hU base₂ base₁ hbase hgood h)
    (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁') (hclosed _) (hclosed _)
    (D₂ (commonLevel ρ ϕ U hU base₂ base₁ hgood K₁ K₁')).isQuotient
    (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁')).isQuotient (D₂.transition hle)
    (FiniteLevelSystem.proj_transition D₂ hle)
    (commonTransition ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h)
    (IsFiniteLevelQuotient.proj_desc _ _ _)
  have h1' : IsFinite (commonTransition ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h) := h1
  have h2' : Etale (commonTransition ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h) := h2
  rw [transition_eq]
  exact ⟨inferInstance, inferInstance⟩

include hbase in
theorem transition_surjective (hs₂ : ∀ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ base₂.toSubgroup → Surjective (D₂ K₂).proj)
    (h' : K₁'.toSubgroup ≤ base₁.toSubgroup) :
    Surjective ((inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed).transition h) := by
  have hs := inducedLevel_proj_surjective ρ ϕ U hU _ _
    (chosen_isGood ρ ϕ U hU base₂ base₁ hbase hgood K₁') (hclosed _)
    (D₂ (chosen ρ ϕ U hU base₂ base₁ hgood K₁')).isQuotient
    (hs₂ _ (chosen_le ρ ϕ U hU base₂ base₁ hgood K₁' h'))
  have hcomp := FiniteLevelSystem.proj_transition
    (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) h
  constructor
  intro y
  obtain ⟨x, hx⟩ := hs.surj y
  refine ⟨(inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed K₁).proj x, ?_⟩
  rw [← Scheme.Hom.comp_apply, hcomp]
  exact hx

end transitions

include hbase in
/-- **The induced tower is smooth below `base₁`** (Va3 3.2.3 2) for `U`), when the tower of the
model of `(G₂,X₂)` is smooth below `base₂` with surjective projections. -/
theorem inducedSystem_isSmoothLevelTower (tower₂ : IsSmoothLevelTower D₂ base₂)
    (hs₂ : ∀ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ base₂.toSubgroup → Surjective (D₂ K₂).proj) :
    IsSmoothLevelTower (inducedSystem ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed) base₁ where
  smooth _ h := (system_smooth ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed tower₂ h).1
  locallyOfFiniteType _ h := (system_smooth ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed tower₂ h).2.1
  quasiCompact _ h := (system_smooth ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed tower₂ h).2.2
  etale _ _ h h' :=
    (transition_finite_etale ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h tower₂ h').2
  finite _ _ h h' :=
    (transition_finite_etale ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h tower₂ h').1
  surjective _ _ h h' :=
    transition_surjective ρ ϕ U hU D₂ base₂ base₁ hbase hgood hclosed h hs₂ h'

end VasiuICM.FiniteLevel.InducedQuotient



