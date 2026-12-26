import RequestProject.Va3.LevelQuotientBaseChange
import RequestProject.Va3.SelfInputs
import RequestProject.Va3.LevelRegularAll

/-!
# Base change of a full prime-to-`p` model along a flat map of arithmetic bases (OPEN-10)

For a full model `C` over `O` with finite transitions and a flat cartesian `B : ArithmeticBaseMap O O'`
(`K' = O' ⊗ K`), with the healthy-regular test classes related by `HealthyRegularBaseChangeTheorem`,
the base change `C.baseChange` is a full model over `O'`: model `𝓜_{O'}`, levels `(𝓜/K)_{O'}` (these are
the quotients of `𝓜_{O'}`, `LevelQuotientBaseChange`), the same base level, the base-changed action,
generic object and identification.
-/

noncomputable section

namespace VasiuICM.Va3.FullModelBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMBaseChange VasiuICM.HeckeICM VasiuICM.GeometricLevelQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    IsFinite (C.levels.transition h))

instance (K : CompactOpenSubgroup Γ) : CompactSpace K.toSubgroup :=
  isCompact_iff_compactSpace.1 K.isCompact'

include hfin in
/-- **The level projections of a full model with finite transitions are geometric quotients.** -/
theorem isGeometric_levels (K : CompactOpenSubgroup Γ) :
    IsGeometric C.action K.toSubgroup (C.levels K).proj := by
  have hreg := FullPrimeToPSourceConclusion.levelRegular_of_finite C hfin K
  haveI := hreg.reduced
  haveI : IsIntegralHom (C.levels K).proj := isIntegralHom_proj_of_finite C.isLimitOfLevels hfin K
  have hlim : IsLimitOfAllLevels C.levels := fun _ g hg => C.isLimitOfLevels g hg
  have hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h) := fun _ _ h => have := hfin h; inferInstance
  have : Surjective (C.levels K).proj := ⟨hreg.surj⟩
  have : IsSchemeTheoreticallyDominant (C.levels K).proj := IsSchemeTheoreticallyDominant.of_isDominant _
  exact ⟨(C.levels K).isQuotient.invariant, inferInstance, inferInstance, hreg.surj,
    fun W _ => (C.levels K).proj.app_injective W,
    fun W hW b => TowerInvariants.isOpen_stab C.levels hlim hA K W hW b,
    fun W hW b hb => TowerInvariants.exists_app_of_invariant C.levels hlim hfin K W hW b hb⟩

variable {O' : Type} [CommRing O'] (B : ArithmeticBaseMap O O') (hflat : Flat B.baseMap)

/-- **The base-changed levels** `(𝓜/K)_{O'}`, quotients of `𝓜_{O'}`. -/
def bcLevels : FiniteLevelSystem (heckeBaseChangeOver B C.action) := fun K =>
  { Q := baseChangeModel B (C.levels K).structMor
    proj := baseChangeMap B (C.levels K).proj (C.levels K).proj_structMor
    isQuotient := VasiuICM.LevelQuotientBaseChange.isFiniteLevelQuotient_baseChange B hflat C.action
      K.toSubgroup (C.levels K).proj (C.levels K).proj_structMor (isGeometric_levels C hfin K) }

omit [IsDomain O] [IsDiscreteValuationRing O] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] in
theorem baseChangeMap_congr {M N : Scheme.{0}} {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    {v w : M ⟶ N} (hvw : v = w) (hv : v ≫ fN = fM) (hw : w ≫ fN = fM) :
    baseChangeMap B v hv = baseChangeMap B w hw := by subst hvw; rfl

theorem bcLevels_structMor (K : CompactOpenSubgroup Γ) :
    (bcLevels C hfin B hflat K).structMor = baseChangeStruct B (C.levels K).structMor :=
  (bcLevels C hfin B hflat K).isQuotient.hom_ext (by
    rw [FiniteLevelQuotient.proj_structMor]
    exact (baseChangeMap_struct B (C.levels K).proj (C.levels K).proj_structMor).symm)

theorem bcLevels_transition {K₁ K₂ : CompactOpenSubgroup Γ} (h : K₁.toSubgroup ≤ K₂.toSubgroup) :
    (bcLevels C hfin B hflat).transition h =
      baseChangeMap B (C.levels.transition h) (C.levels.transition_structMor h) := by
  refine (bcLevels C hfin B hflat K₁).isQuotient.hom_ext ?_
  rw [FiniteLevelSystem.proj_transition]
  change baseChangeMap B (C.levels K₂).proj (C.levels K₂).proj_structMor =
    baseChangeMap B (C.levels K₁).proj (C.levels K₁).proj_structMor ≫ baseChangeMap B _ _
  rw [baseChangeMap_comp]
  exact baseChangeMap_congr B (C.levels.proj_transition h).symm _ _

/-- **The base-changed tower is smooth below the same base level.** -/
theorem isSmoothLevelTower_bc : IsSmoothLevelTower (bcLevels C hfin B hflat) C.baseLevel where
  smooth _ hH := by
    rw [bcLevels_structMor]; exact baseChange_smooth B _ (C.smoothTower.smooth hH)
  locallyOfFiniteType _ hH := by
    rw [bcLevels_structMor]
    haveI := C.smoothTower.locallyOfFiniteType hH
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  quasiCompact _ hH := by
    rw [bcLevels_structMor]
    haveI := C.smoothTower.quasiCompact hH
    exact inferInstanceAs (QuasiCompact (pullback.snd _ _))
  etale _ _ h hH := by
    rw [bcLevels_transition]
    exact MorphismProperty.of_isPullback (isPullback_baseChangeMap B _ _) (C.smoothTower.etale h hH)
  finite _ _ h hH := by
    rw [bcLevels_transition]
    exact MorphismProperty.of_isPullback (isPullback_baseChangeMap B _ _) (C.smoothTower.finite h hH)
  surjective _ _ h hH := by
    rw [bcLevels_transition]
    exact MorphismProperty.of_isPullback (isPullback_baseChangeMap B _ _) (C.smoothTower.surjective h hH)

/-- **`𝓜_{O'}` is the limit of the base-changed levels.** -/
theorem isLimit_bc ⦃Z : Scheme.{0}⦄ (g : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (bcLevels C hfin B hflat K).Q)
    (hg : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      g K₁ ≫ (bcLevels C hfin B hflat).transition h = g K₂) :
    ∃! v : Z ⟶ baseChangeModel B C.structureMorphism, ∀ K, v ≫ (bcLevels C hfin B hflat K).proj = g K := by
  let P : ∀ K : CompactOpenSubgroup Γ, (bcLevels C hfin B hflat K).Q ⟶ (C.levels K).Q := fun K =>
    baseChangeProj B (C.levels K).structMor
  let S : ∀ K : CompactOpenSubgroup Γ, (bcLevels C hfin B hflat K).Q ⟶ baseScheme O' := fun K =>
    baseChangeStruct B (C.levels K).structMor
  let g₀ : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (C.levels K).Q := fun K => g K ≫ P K
  have htrP : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      (bcLevels C hfin B hflat).transition h ≫ P K₂ = P K₁ ≫ C.levels.transition h := fun K₁ K₂ h =>
    (congrArg (· ≫ P K₂) (bcLevels_transition C hfin B hflat h)).trans
      (baseChangeMap_proj B (C.levels.transition h) (C.levels.transition_structMor h))
  have htrS : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      (bcLevels C hfin B hflat).transition h ≫ S K₂ = S K₁ := fun K₁ K₂ h =>
    (congrArg (· ≫ S K₂) (bcLevels_transition C hfin B hflat h)).trans
      (baseChangeMap_struct B (C.levels.transition h) (C.levels.transition_structMor h))
  have hg₀ : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      g₀ K₁ ≫ C.levels.transition h = g₀ K₂ := fun K₁ K₂ h =>
    ((Category.assoc _ _ _).trans (congrArg (g K₁ ≫ ·) (htrP h).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P K₂) (hg h)))
  obtain ⟨v₀, hv₀, hu₀⟩ := C.isLimitOfLevels g₀ hg₀
  let K₀ := C.baseLevel
  let s : Z ⟶ baseScheme O' := g K₀ ≫ S K₀
  have hgS : ∀ ⦃K₁ K₂ : CompactOpenSubgroup Γ⦄ (h : K₁.toSubgroup ≤ K₂.toSubgroup),
      g K₂ ≫ S K₂ = g K₁ ≫ S K₁ := fun K₁ K₂ h =>
    (congrArg (· ≫ S K₂) (hg h)).symm.trans ((Category.assoc _ _ _).trans (congrArg (g K₁ ≫ ·) (htrS h)))
  have hs : ∀ K, g K ≫ S K = s := by
    intro K
    have h1 : (K.inf K₀).toSubgroup ≤ K.toSubgroup := inf_le_left
    have h2 : (K.inf K₀).toSubgroup ≤ K₀.toSubgroup := inf_le_right
    exact (hgS h1).trans (hgS h2).symm
  have hPS : ∀ K, P K ≫ (C.levels K).structMor = S K ≫ B.baseMap := fun K => pullback.condition
  have hcomm : v₀ ≫ C.structureMorphism = s ≫ B.baseMap := by
    have e1 : v₀ ≫ C.structureMorphism = (v₀ ≫ (C.levels K₀).proj) ≫ (C.levels K₀).structMor :=
      (congrArg (v₀ ≫ ·) (C.levels K₀).proj_structMor.symm).trans (Category.assoc _ _ _).symm
    rw [e1, hv₀ K₀]
    exact (Category.assoc _ _ _).trans ((congrArg (g K₀ ≫ ·) (hPS K₀)).trans (Category.assoc _ _ _).symm)
  let L : Z ⟶ baseChangeModel B C.structureMorphism := pullback.lift v₀ s hcomm
  have hL1 : L ≫ baseChangeProj B C.structureMorphism = v₀ := pullback.lift_fst _ _ _
  have hL2 : L ≫ baseChangeStruct B C.structureMorphism = s := pullback.lift_snd _ _ _
  have hprojP : ∀ K, (bcLevels C hfin B hflat K).proj ≫ P K =
      baseChangeProj B C.structureMorphism ≫ (C.levels K).proj := fun K =>
    baseChangeMap_proj B (C.levels K).proj (C.levels K).proj_structMor
  have hprojS : ∀ K, (bcLevels C hfin B hflat K).proj ≫ S K = baseChangeStruct B C.structureMorphism :=
    fun K => baseChangeMap_struct B (C.levels K).proj (C.levels K).proj_structMor
  refine ⟨L, fun K => ?_, fun v hv => ?_⟩
  · refine baseChange_hom_ext B ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (hprojP K)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (C.levels K).proj) hL1).trans (hv₀ K))))
    · exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (hprojS K)).trans (hL2.trans (hs K).symm))
  · refine baseChange_hom_ext B ?_ ?_
    · refine (hu₀ _ fun K => ?_).trans hL1.symm
      exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (hprojP K).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P K) (hv K))))
    · refine Eq.trans ?_ hL2.symm
      exact (congrArg (v ≫ ·) (hprojS K₀).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S K₀) (hv K₀)))

omit [IsDomain O] [IsDiscreteValuationRing O] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] in
/-- The base-changed generic identification is equivariant for the base-changed actions. -/
theorem genericIso_equivariant_bc (γ : Γ) :
    genericFibreMap (heckeBaseChangeOver B C.action γ).toHom (AutOver.toHom_over _) ≫
        (baseChangeGenericIso B C.genericIso C.core.genericIso_over).hom =
      (baseChangeGenericIso B C.genericIso C.core.genericIso_over).hom ≫
        ((baseChangeAut B.genericMap C.genericStruct).comp C.genericAction γ).toHom := by
  have h1 : genericFibreMap (heckeBaseChangeOver B C.action γ).toHom (AutOver.toHom_over _) ≫
      (genericFibreBaseChangeIso B C.structureMorphism).hom = _ :=
    genericFibreBaseChangeIso_equivariant B (C.action γ)
  have h2 := congrGenericBaseChange_equivariant B C.genericIso C.core.genericIso_over
    (genericAut C.structureMorphism (C.action γ))
  have h3 : conjAut C.genericIso C.core.genericIso_over (genericAut C.structureMorphism (C.action γ)) =
      C.genericAction γ := by
    apply AutOver.toHom_injective
    rw [conjAut_toHom, genericAut_toHom, Iso.inv_comp_eq]
    exact C.genericIso_equivariant γ
  rw [h3] at h2
  simp only [baseChangeGenericIso, Iso.trans_hom, MonoidHom.comp_apply]
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

variable (hB : IsCartesian B) {T' : HealthyRegularTestClass O'}
  (hR : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O'), T'.IsHealthyRegular fY →
    T.IsHealthyRegular (fY ≫ B.baseMap))

/-- **Va3 3.2.3.3 for full models (OPEN-10): the base change of a full prime-to-`p` model with finite
transitions along a flat cartesian map of DVRs is a full prime-to-`p` model.** -/
def baseChange : FullPrimeToPSourceConclusion Γ T' where
  model := baseChangeModel B C.structureMorphism
  structureMorphism := baseChangeStruct B C.structureMorphism
  generic := pullback C.genericStruct B.genericMap
  genericStruct := pullback.snd C.genericStruct B.genericMap
  genericIso := baseChangeGenericIso B C.genericIso C.core.genericIso_over
  core :=
    { flat := baseChange_flat B _ C.core.flat
      surjective := by
        haveI := C.core.surjective
        exact inferInstanceAs (Surjective (pullback.snd _ _))
      quasiCompact := by
        haveI := C.core.quasiCompact
        exact inferInstanceAs (QuasiCompact (pullback.snd _ _))
      genericIso_over := baseChangeGenericIso_over B C.genericIso C.core.genericIso_over
      extensionProperty :=
        hasExtensionProperty_baseChange_of_restrict B hB hR C.core.extensionProperty }
  action := heckeBaseChangeOver B C.action
  genericAction := (baseChangeAut B.genericMap C.genericStruct).comp C.genericAction
  genericIso_equivariant := genericIso_equivariant_bc C B
  levels := bcLevels C hfin B hflat
  baseLevel := C.baseLevel
  smoothTower := isSmoothLevelTower_bc C hfin B hflat
  levelPresentation hK :=
    finiteTransitionPresentation_proj_of_le _ (isSmoothLevelTower_bc C hfin B hflat)
      (isLimit_bc C hfin B hflat) hK
  isLimitOfLevels := isLimit_bc C hfin B hflat

/-- The base change keeps finite transitions. -/
theorem baseChange_finite ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup) :
    IsFinite ((baseChange C hfin B hflat hB hR).levels.transition h) := by
  change IsFinite ((bcLevels C hfin B hflat).transition h)
  rw [bcLevels_transition]
  exact MorphismProperty.of_isPullback (isPullback_baseChangeMap B _ _) (hfin h)

end VasiuICM.Va3.FullModelBaseChange
