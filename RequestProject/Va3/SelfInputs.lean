import RequestProject.Va3.ClosedPieceFullModel
import RequestProject.Va3.QuotientRestrictOpen
import RequestProject.Va3.TowerInvariants
import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Conditional.Va3FlatGenericFibreDensity

/-!
# The inputs of the closed piece for `ϕ = id` (non-vacuity of Va3 6.2.3, direction 1)

For any full model `C` with finite transitions over a DVR, with `ϕ = id`, `N` the generic fibre of
`C.model` and `ψ` its inclusion, the generic tower `DN K` = the generic part of `C.model/K`
(`QuotientRestrict.isFiniteLevelQuotient_res`) and the embeddings `K₂ = K₁`, `j` the identification of the
generic part with the generic fibre, give `selfInputs : Inputs C id DN ψ`. So every hypothesis of
`closedPieceFullModel` can hold together, for instance for the modular `GL₂` tower.
-/

noncomputable section

namespace VasiuICM.Va3.SelfInputs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPieceModel VasiuICM.QuotientRestrict
  VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    IsFinite (C.levels.transition h))

local instance : IsOpenImmersion (genericInclusion O) := genericInclusion_isOpenImmersion O

/-- The generic part of `C.model`. -/
abbrev UC : C.model.Opens := C.structureMorphism ⁻¹ᵁ (genericInclusion O).opensRange

/-- The generic part of `C.model/K`. -/
abbrev DK (K : CompactOpenSubgroup Γ) : (C.levels K).Q.Opens :=
  (C.levels K).structMor ⁻¹ᵁ (genericInclusion O).opensRange

theorem hUD (K : CompactOpenSubgroup Γ) : (C.levels K).proj ⁻¹ᵁ DK C K = UC C := by
  rw [← Scheme.Hom.comp_preimage, FiniteLevelQuotient.proj_structMor]

theorem hU : ∀ γ ∈ (MonoidHom.id Γ).range, ∀ x ∈ (UC C : Set C.model),
    (C.action γ).toHom.base x ∈ (UC C : Set C.model) := by
  intro γ _ x hx
  have e := congrArg (fun φ : C.model ⟶ baseScheme O => φ.base x) (AutOver.toHom_over (C.action γ))
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
  show C.structureMorphism.base ((C.action γ).toHom.base x) ∈
    ((genericInclusion O).opensRange : Set (baseScheme O))
  rw [e]; exact hx

/-- The generic fibre of `C.model`, its action and its inclusion. -/
abbrev N : Scheme.{0} := genericFibre C.structureMorphism
abbrev ρN : HeckeAction Γ (genericFibreStruct C.structureMorphism) :=
  (HeckeICM.genericAut C.structureMorphism).comp C.action
abbrev ψ : N C ⟶ C.model := genericFibreProj C.structureMorphism

theorem range_ψ : Set.range (ψ C).base = (UC C : Set C.model) :=
  IsOpenImmersion.range_pullbackFst (genericInclusion O) C.structureMorphism

instance : IsOpenImmersion (ψ C) := isOpenImmersion_genericFibreProj _

/-- `N ≅ UC`. -/
def e : N C ≅ (UC C : Scheme) :=
  IsOpenImmersion.isoOfRangeEq (ψ C) (UC C).ι (by rw [Scheme.Opens.range_ι, range_ψ])

@[reassoc (attr := simp)] theorem e_ι : (e C).hom ≫ (UC C).ι = ψ C :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem e_equivariant (γ : Γ) :
    (ρN C γ).toHom ≫ (e C).hom = (e C).hom ≫ ((ρU C.action (UC C) (hU C)) γ).toHom := by
  rw [← cancel_mono (UC C).ι, Category.assoc, e_ι, Category.assoc, restrictActionVia_ι,
    e_ι_assoc, MonoidHom.id_apply]
  simp only [ρN, MonoidHom.comp_apply, HeckeICM.genericAut_toHom, ψ, genericFibreMap_proj]

/-- A level quotient of `UC` is one of `N`. -/
theorem isQuotient_e {H : Subgroup Γ} {Q : Scheme.{0}} {r : (UC C : Scheme) ⟶ Q}
    (h : IsFiniteLevelQuotient (ρU C.action (UC C) (hU C)) H r) :
    IsFiniteLevelQuotient (ρN C) H ((e C).hom ≫ r) where
  invariant γ hγ := by rw [reassoc_of% (e_equivariant C γ), h.invariant γ hγ]
  universal Z g hg := by
    have hg' : ∀ γ ∈ H, ((ρU C.action (UC C) (hU C)) γ).toHom ≫ (e C).inv ≫ g = (e C).inv ≫ g := by
      intro γ hγ
      have he : ((ρU C.action (UC C) (hU C)) γ).toHom ≫ (e C).inv = (e C).inv ≫ (ρN C γ).toHom := by
        rw [Iso.comp_inv_eq, Category.assoc, e_equivariant, Iso.inv_hom_id_assoc]
      rw [reassoc_of% he, hg γ hγ]
    obtain ⟨k, hk, hu⟩ := h.universal _ hg'
    have hk : r ≫ k = (e C).inv ≫ g := hk
    refine ⟨k, (show ((e C).hom ≫ r) ≫ k = g by rw [Category.assoc, hk, Iso.hom_inv_id_assoc]),
      fun k' hk' => hu k' ?_⟩
    have hk' : ((e C).hom ≫ r) ≫ k' = g := hk'
    show r ≫ k' = (e C).inv ≫ g
    rw [← hk', Category.assoc, Iso.inv_hom_id_assoc]

include hfin

theorem isQuotient_DN (K : CompactOpenSubgroup Γ) :
    IsFiniteLevelQuotient (ρN C) K.toSubgroup
      ((e C).hom ≫ res (C.levels K).proj (UC C) (DK C K) (hUD C K)) := by
  have hreg := levelRegular_of_finite C hfin K
  have := hreg.reduced
  have : IsIntegralHom (C.levels K).proj := isIntegralHom_proj_of_finite C.isLimitOfLevels hfin K
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isCompact'
  have hlim : IsLimitOfAllLevels C.levels := fun _ g hg => C.isLimitOfLevels g hg
  have hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h) := fun _ _ h => have := hfin h; inferInstance
  exact isQuotient_e C (isFiniteLevelQuotient_res C.action K.toSubgroup (C.levels K).proj
    (C.levels K).isQuotient.invariant (UC C) (DK C K) (hUD C K) (hU C) hreg.surj
    (fun W hW b => TowerInvariants.isOpen_stab C.levels hlim hA K W hW b)
    (fun W hW b hb => TowerInvariants.exists_app_of_invariant C.levels hlim hfin K W hW b hb))

/-- **The generic tower of `C`.** -/
def DN : FiniteLevelSystem (ρN C) := fun K =>
  ⟨(DK C K : Scheme), (e C).hom ≫ res (C.levels K).proj (UC C) (DK C K) (hUD C K), isQuotient_DN C hfin K⟩

@[reassoc] theorem DN_proj_ι (K : CompactOpenSubgroup Γ) :
    (DN C hfin K).proj ≫ (DK C K).ι = ψ C ≫ (C.levels K).proj := by
  change ((e C).hom ≫ res _ _ _ _) ≫ _ = _
  rw [Category.assoc, res_ι, e_ι_assoc]

@[reassoc] theorem DN_transition_ι {K K' : CompactOpenSubgroup Γ} (h : K.toSubgroup ≤ K'.toSubgroup) :
    (DN C hfin).transition h ≫ (DK C K').ι = (DK C K).ι ≫ C.levels.transition h := by
  apply (DN C hfin K).isQuotient.hom_ext
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (DK C K').ι)
    ((DN C hfin).proj_transition h)).trans (DN_proj_ι C hfin K'))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.levels.transition h) (DN_proj_ι C hfin K)).trans
      ((Category.assoc _ _ _).trans (congrArg (ψ C ≫ ·) (C.levels.proj_transition h))))).symm

theorem DN_transition_eq {K K' : CompactOpenSubgroup Γ} (h : K.toSubgroup ≤ K'.toSubgroup) :
    (DN C hfin).transition h = ((C.levels K).Q.isoOfEq (show DK C K = C.levels.transition h ⁻¹ᵁ DK C K' by
      rw [← Scheme.Hom.comp_preimage, FiniteLevelSystem.transition_structMor])).hom ≫
      (C.levels.transition h ∣_ DK C K') := by
  refine (cancel_mono (DK C K').ι).1 ((DN_transition_ι C hfin h).trans ?_)
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (morphismRestrict_ι _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.levels.transition h)
      (Scheme.isoOfEq_hom_ι _ _))))).symm

theorem DN_finite {K K' : CompactOpenSubgroup Γ} (h : K.toSubgroup ≤ K'.toSubgroup) :
    IsFinite ((DN C hfin).transition h) := by
  have := hfin h
  have h1 : IsFinite (C.levels.transition h ∣_ DK C K') := inferInstance
  rw [DN_transition_eq]
  exact @IsFinite.instCompScheme _ _ _ _ _ (@IsFinite.instOfIsIsoScheme _ _ _ (Iso.isIso_hom _)) h1

theorem DN_isLimit : IsLimitOfAllLevels (DN C hfin) := by
  intro Z g hg
  set g' : ∀ K : CompactOpenSubgroup Γ, Z ⟶ (C.levels K).Q := fun K => g K ≫ (DK C K).ι
  have hg' : ∀ ⦃K K' : CompactOpenSubgroup Γ⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
      g' K ≫ C.levels.transition h = g' K' := by
    intro K K' h
    exact (Category.assoc _ _ _).trans ((congrArg (g K ≫ ·) (DN_transition_ι C hfin h).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (DK C K').ι) (hg h))))
  obtain ⟨v₀, hv₀, hu₀⟩ := C.isLimitOfLevels g' hg'
  have hrange : Set.range v₀.base ⊆ Set.range (UC C).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have e1 := congrArg (fun φ : Z ⟶ baseScheme O => φ.base z)
      (show v₀ ≫ C.structureMorphism = g' C.baseLevel ≫ (C.levels C.baseLevel).structMor by
        rw [← hv₀, Category.assoc, FiniteLevelQuotient.proj_structMor])
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e1
    show C.structureMorphism.base (v₀.base z) ∈ ((genericInclusion O).opensRange : Set (baseScheme O))
    rw [e1]
    exact ((g C.baseLevel).base z).2
  set w := IsOpenImmersion.lift (UC C).ι v₀ hrange ≫ (e C).inv
  have hw : w ≫ ψ C = v₀ := by
    simp only [w, Category.assoc]
    rw [show (e C).inv ≫ ψ C = (UC C).ι by rw [Iso.inv_comp_eq, e_ι], IsOpenImmersion.lift_fac]
  refine ⟨w, fun K => ?_, fun w' hw' => ?_⟩
  · refine (cancel_mono (DK C K).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (DN_proj_ι C hfin K)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (C.levels K).proj) hw).trans (hv₀ K))))
  · refine (cancel_mono (ψ C)).1 (hw ▸ hu₀ _ fun K => ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (w' ≫ ·) (DN_proj_ι C hfin K).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (DK C K).ι) (hw' K))))

omit hfin in
/-- The generic part of a level is its generic fibre. -/
def jIso (K : CompactOpenSubgroup Γ) : (DK C K : Scheme) ≅ genericFibre (C.levels K).structMor :=
  haveI := isOpenImmersion_genericFibreProj (C.levels K).structMor
  IsOpenImmersion.isoOfRangeEq (DK C K).ι (genericFibreProj (C.levels K).structMor) (by
    rw [Scheme.Opens.range_ι]
    exact (IsOpenImmersion.range_pullbackFst (genericInclusion O) _).symm)

omit hfin in
@[reassoc (attr := simp)] theorem jIso_fac (K : CompactOpenSubgroup Γ) :
    (jIso C K).hom ≫ genericFibreProj (C.levels K).structMor = (DK C K).ι := by
  haveI := isOpenImmersion_genericFibreProj (C.levels K).structMor
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The embedding at `K₂ = K₁`. -/
def embedding (K : CompactOpenSubgroup Γ) :
    GenericLevelEmbedding C (MonoidHom.id Γ) (DN C hfin) (ψ C) K K where
  comap_eq := Subgroup.comap_id _
  j := (jIso C K).hom
  isOpenImmersion := @IsOpenImmersion.of_isIso _ _ _ (Iso.isIso_hom (jIso C K))
  isClosed_range := by
    have : Set.range (jIso C K).hom.base = Set.univ :=
      Set.range_eq_univ.2 (@Scheme.Hom.homeomorph _ _ (jIso C K).hom (Iso.isIso_hom _)).surjective
    exact this ▸ isClosed_univ
  fac := (congrArg ((DN C hfin K).proj ≫ ·) (jIso_fac C K)).trans (DN_proj_ι C hfin K)

/-- **The inputs of the closed piece for `ϕ = id`.** -/
def selfInputs : Inputs C (MonoidHom.id Γ) (DN C hfin) (ψ C) where
  finite := hfin
  ϖ := (IsDiscreteValuationRing.exists_irreducible O).choose
  irreducible := (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  continuous := continuous_id
  proper K₂ := K₂.isCompact
  embed K₁ K₀ h := ⟨K₁, by simpa using h, ⟨embedding C hfin K₁⟩⟩
  surj K := by
    have := (levelRegular_of_finite C hfin K).surj
    change Function.Surjective ((e C).hom ≫ res _ _ _ _).base
    rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (res_surjective _ _ _ _ this).comp (ConcreteCategory.bijective_of_isIso (e C).hom.base).2
  equivariant γ := by
    simp only [ρN, MonoidHom.comp_apply, HeckeICM.genericAut_toHom, ψ, genericFibreMap_proj,
      MonoidHom.id_apply]
  bound K₁ := ⟨K₁, by simp⟩
  liesOver := genericFibre_condition _
  isLimit := DN_isLimit C hfin
  finite₁ _ _ h := DN_finite C hfin h

theorem vset_eq_univ (K : CompactOpenSubgroup Γ) :
    ClosedPiece.Vset C.levels (Set.range (ψ C).base) K = Set.univ := by
  have hd : closure (Set.range (ψ C).base) = Set.univ := by
    have := C.core.flat
    exact (denseRange_genericFibreProj_of_flat C.structureMorphism).closure_range
  have hs := (levelRegular_of_finite C hfin K).surj
  apply Set.eq_univ_of_univ_subset
  calc Set.univ = (C.levels K).proj.base '' Set.univ := (Set.image_univ_of_surjective hs).symm
    _ = (C.levels K).proj.base '' closure (Set.range (ψ C).base) := by rw [hd]
    _ ⊆ closure ((C.levels K).proj.base '' Set.range (ψ C).base) :=
        image_closure_subset_closure_image (C.levels K).proj.base.hom.continuous

theorem family_eq_top (i) : family C (ψ C) i = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  show (C.levels i.1).proj.base x ∈ ClosedPiece.Vset C.levels (Set.range (ψ C).base) i.1
  rw [vset_eq_univ C hfin]; trivial

theorem isIso_incl : IsIso (incl C (ψ C)) := by
  have h : ClopenInter.ideal (family C (ψ C)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro i
    have : IsIso (⊤ : C.model.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
    rw [family_eq_top C hfin i, Scheme.Hom.ker_eq_bot_of_isIso]
  exact (Scheme.isIso_subschemeι_iff_eq_bot _).2 h

/-- **The closed piece of `C` for `ϕ = id` is surjective onto `Spec O`.** -/
theorem surjective_structureMorphism : Surjective (structureMorphism C (ψ C)) := by
  have := C.core.surjective
  have := isIso_incl C hfin
  infer_instance

/-- **Non-vacuity of Va3 6.2.3, direction 1**: for any full model `C` with finite transitions,
`closedPieceFullModel` applies with `ϕ = id`, every hypothesis proved except density of the generic
fibres of the test schemes. -/
def selfFullModel (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base) :
    FullPrimeToPSourceConclusion Γ T :=
  closedPieceFullModel (selfInputs C hfin) C.baseLevel (by simp) genericDense
    (surjective_structureMorphism C hfin)

end VasiuICM.Va3.SelfInputs
