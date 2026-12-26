import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# A full model restricted to its base level

`restrictToBase C`: the full model `C` for `Γ`, with the acting group cut down to the base level
`H₀` (open and compact). Its levels are those of `C` at the levels of `Γ` inside `H₀`; all its
transitions are finite étale (`restrictToBase_finite`). Used for the Lean instance of the non-vacuity
check of Va3 6.2.3, direction 1, where every transition must be finite.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

/-- The base level as a group. -/
abbrev BaseGroup := C.baseLevel.toSubgroup

/-- A level of the base group as a level of `Γ`. -/
def up (K : CompactOpenSubgroup (BaseGroup C)) : CompactOpenSubgroup Γ where
  toSubgroup := K.toSubgroup.map C.baseLevel.toSubgroup.subtype
  isCompact' := K.isCompact'.image continuous_subtype_val
  isOpen' := C.baseLevel.isOpen'.isOpenMap_subtype_val _ K.isOpen'

theorem up_le (K : CompactOpenSubgroup (BaseGroup C)) :
    (up C K).toSubgroup ≤ C.baseLevel.toSubgroup := by
  rintro _ ⟨k, -, rfl⟩; exact k.2

theorem up_mono {K K' : CompactOpenSubgroup (BaseGroup C)} (h : K.toSubgroup ≤ K'.toSubgroup) :
    (up C K).toSubgroup ≤ (up C K').toSubgroup := Subgroup.map_mono h

/-- The restricted action. -/
abbrev actionB : HeckeAction (BaseGroup C) C.structureMorphism :=
  C.action.comp C.baseLevel.toSubgroup.subtype

theorem isQuotient_up (K : CompactOpenSubgroup (BaseGroup C)) :
    IsFiniteLevelQuotient (actionB C) K.toSubgroup (C.levels (up C K)).proj where
  invariant γ hγ := (C.levels (up C K)).isQuotient.invariant _ ⟨γ, hγ, rfl⟩
  universal Z g hg := (C.levels (up C K)).isQuotient.universal g (by
    rintro _ ⟨k, hk, rfl⟩; exact hg k hk)

/-- The levels. -/
def levelsB : FiniteLevelSystem (actionB C) := fun K =>
  ⟨(C.levels (up C K)).Q, (C.levels (up C K)).proj, isQuotient_up C K⟩

theorem levelsB_transition {K K' : CompactOpenSubgroup (BaseGroup C)}
    (h : K.toSubgroup ≤ K'.toSubgroup) :
    (levelsB C).transition h = C.levels.transition (up_mono C h) := by
  apply ((levelsB C) K).isQuotient.hom_ext
  rw [FiniteLevelSystem.proj_transition]
  exact (C.levels.proj_transition (up_mono C h)).symm

/-- The whole base group as a level. -/
def topLevel [CompactSpace C.baseLevel.toSubgroup] : CompactOpenSubgroup (BaseGroup C) where
  toSubgroup := ⊤
  isCompact' := isCompact_univ
  isOpen' := isOpen_univ

theorem smoothTowerB [CompactSpace C.baseLevel.toSubgroup] :
    IsSmoothLevelTower (levelsB C) (topLevel C) where
  smooth K _ := C.smoothTower.smooth (up_le C K)
  locallyOfFiniteType K _ := C.smoothTower.locallyOfFiniteType (up_le C K)
  quasiCompact K _ := C.smoothTower.quasiCompact (up_le C K)
  etale K K' h _ := by rw [levelsB_transition]; exact C.smoothTower.etale _ (up_le C K')
  finite K K' h _ := by rw [levelsB_transition]; exact C.smoothTower.finite _ (up_le C K')
  surjective K K' h _ := by rw [levelsB_transition]; exact C.smoothTower.surjective _ (up_le C K')

/-- `K ∩ H₀` as a level of the base group. -/
def down (K : CompactOpenSubgroup Γ) : CompactOpenSubgroup (BaseGroup C) where
  toSubgroup := (K.toSubgroup ⊓ C.baseLevel.toSubgroup).comap C.baseLevel.toSubgroup.subtype
  isCompact' := by
    have : CompactSpace C.baseLevel.toSubgroup := isCompact_iff_compactSpace.1 C.baseLevel.isCompact'
    have ho : IsOpen (((K.toSubgroup ⊓ C.baseLevel.toSubgroup).comap
        C.baseLevel.toSubgroup.subtype : Subgroup (BaseGroup C)) : Set (BaseGroup C)) :=
      (K.isOpen'.inter C.baseLevel.isOpen').preimage continuous_subtype_val
    exact (Subgroup.isClosed_of_isOpen _ ho).isCompact
  isOpen' := (K.isOpen'.inter C.baseLevel.isOpen').preimage continuous_subtype_val

theorem up_down_le (K : CompactOpenSubgroup Γ) : (up C (down C K)).toSubgroup ≤ K.toSubgroup := by
  rintro _ ⟨k, hk, rfl⟩; exact hk.1

theorem down_mono {K K' : CompactOpenSubgroup Γ} (h : K.toSubgroup ≤ K'.toSubgroup) :
    (down C K).toSubgroup ≤ (down C K').toSubgroup :=
  Subgroup.comap_mono (inf_le_inf_right _ h)

theorem le_down_up (K : CompactOpenSubgroup (BaseGroup C)) : K.toSubgroup ≤ (down C (up C K)).toSubgroup :=
  fun k hk => ⟨⟨k, hk, rfl⟩, k.2⟩

omit [IsTopologicalGroup Γ] in
theorem transition_refl (K : CompactOpenSubgroup Γ) : C.levels.transition (le_refl K.toSubgroup) = 𝟙 _ := by
  apply (C.levels K).isQuotient.hom_ext
  rw [FiniteLevelSystem.proj_transition, Category.comp_id]

theorem isLimitB : IsLimitOfLevels (levelsB C) := by
  intro Z g hg
  set g' : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (C.levels K).Q :=
    fun K => g (down C K) ≫ C.levels.transition (up_down_le C K)
  have hg' : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      g' K₁ ≫ C.levels.transition h = g' K₂ := by
    intro K₁ K₂ h
    have e := hg (down_mono C h)
    rw [levelsB_transition] at e
    exact (Category.assoc _ _ _).trans ((congrArg (g (down C K₁) ≫ ·)
      ((C.levels.transition_comp (up_down_le C K₁) h).trans
        (C.levels.transition_comp (up_mono C (down_mono C h)) (up_down_le C K₂)).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.levels.transition (up_down_le C K₂)) e)))
  obtain ⟨v, hv, hu⟩ := C.isLimitOfLevels g' hg'
  refine ⟨v, fun K => ?_, fun v' hv' => hu v' fun K => ?_⟩
  · have e := hg (le_down_up C K)
    rw [levelsB_transition] at e
    change v ≫ (C.levels (up C K)).proj = g K
    refine (hv (up C K)).trans ?_
    exact (congrArg (· ≫ C.levels.transition (up_down_le C (up C K))) e.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (g K ≫ ·)
        ((C.levels.transition_comp _ _).trans (transition_refl C (up C K)))).trans (Category.comp_id _)))
  · have := hv' (down C K)
    change v' ≫ (C.levels (up C (down C K))).proj = g (down C K) at this
    exact ((congrArg (v' ≫ ·) (C.levels.proj_transition (up_down_le C K)).symm).trans
      (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ C.levels.transition (up_down_le C K)) this)

instance (C : FullPrimeToPSourceConclusion Γ T) : CompactSpace C.baseLevel.toSubgroup :=
  isCompact_iff_compactSpace.1 C.baseLevel.isCompact'

/-- **The full model with the acting group cut down to the base level.** -/
def restrictToBase : FullPrimeToPSourceConclusion (BaseGroup C) T where
  model := C.model
  structureMorphism := C.structureMorphism
  generic := C.generic
  genericStruct := C.genericStruct
  genericIso := C.genericIso
  core := C.core
  action := actionB C
  genericAction := C.genericAction.comp C.baseLevel.toSubgroup.subtype
  genericIso_equivariant γ := C.genericIso_equivariant γ
  levels := levelsB C
  baseLevel := topLevel C
  smoothTower := smoothTowerB C
  levelPresentation hK := finiteTransitionPresentation_proj_of_le _ (smoothTowerB C) (isLimitB C) hK
  isLimitOfLevels := isLimitB C

/-- **All transitions of the restricted model are finite.** -/
theorem restrictToBase_finite ⦃H H' : CompactOpenSubgroup (BaseGroup C)⦄
    (h : H.toSubgroup ≤ H'.toSubgroup) : IsFinite ((restrictToBase C).levels.transition h) := by
  change IsFinite ((levelsB C).transition h)
  rw [levelsB_transition]; exact C.smoothTower.finite _ (up_le C H')

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
