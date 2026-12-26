import RequestProject.Va3.ClosedPieceModel

/-!
# The generic fibre of the closed piece is `Sh(G₁,X₁)/H_{1,p}` (OPEN-9)

For an embedding `E` at `(K₁, K₂)`, the generic fibre of the closed piece maps into the generic fibre of
`C.model/K₂` inside the image of `Sh_{K₁}(G₁)`, hence to `Sh_{K₁}(G₁)` (`θE`). These maps are compatible
(`θE_transition`), so they define `θ` into `N = lim Sh_{K₁}(G₁)`, inverse to the lift of `ψ`
(`genericIso`).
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

include I

omit I in
theorem isOpenImmersion_genericFibreProj {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O) :
    IsOpenImmersion (genericFibreProj fY) := by
  have := genericInclusion_isOpenImmersion O
  show IsOpenImmersion (pullback.fst _ _); infer_instance

/-- The admissible index of an embedded level. -/
def admIdx {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) :
    {K : CompactOpenSubgroup Γ // Admissible C.levels (Set.range ψ.base) K} :=
  ⟨K₂, admissible_of_embedding I.finite I.irreducible E (I.surj K₁)⟩

theorem incl_proj_mem {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (x : model C ψ) :
    (C.levels K₂).proj.base ((incl C ψ).base x) ∈ Vset C.levels (Set.range ψ.base) K₂ :=
  ClopenInter.range_interι_subset (family C ψ) (admIdx I E) (isClosed_W C.levels _ _) ⟨x, rfl⟩

omit I in
/-- The generic fibre of the closed piece. -/
abbrev genericModel := genericFibre (structureMorphism C ψ)

omit I in
/-- The map from the generic fibre of the closed piece to the generic fibre of the level `K₂`. -/
def toLevel (K₂ : CompactOpenSubgroup Γ) :
    genericModel (C := C) (ψ := ψ) ⟶ genericFibre (C.levels K₂).structMor :=
  genericFibreMap (incl C ψ ≫ (C.levels K₂).proj)
    (by rw [Category.assoc, FiniteLevelQuotient.proj_structMor])

/-- **The map to `Sh_{K₁}(G₁)` at an embedded level.** -/
def θE {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : genericModel (C := C) (ψ := ψ) ⟶ (DN K₁).Q :=
  haveI := E.isOpenImmersion
  IsOpenImmersion.lift E.j (toLevel K₂) (by
    rintro _ ⟨x, rfl⟩
    rw [← vset_inter I.finite I.irreducible E (I.surj K₁)]
    show (genericFibreProj (C.levels K₂).structMor).base ((toLevel K₂).base x) ∈
      Vset C.levels (Set.range ψ.base) K₂
    rw [← Scheme.Hom.comp_apply, toLevel, genericFibreMap_proj, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact incl_proj_mem I E _)

@[reassoc (attr := simp)] theorem θE_j {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : θE I E ≫ E.j = toLevel K₂ := by
  have := E.isOpenImmersion
  exact IsOpenImmersion.lift_fac _ _ _

omit I in
/-- **Compatibility of the embeddings with the level changes.** -/
theorem j_transition {K₁ K₁' : CompactOpenSubgroup Γ₁} {K₂ K₂' : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (h₁ : K₁'.toSubgroup ≤ K₁.toSubgroup) (h₂ : K₂'.toSubgroup ≤ K₂.toSubgroup) :
    DN.transition h₁ ≫ E.j = E'.j ≫ genericFibreMap (C.levels.transition h₂)
      (FiniteLevelSystem.transition_structMor _ h₂) := by
  have := isOpenImmersion_genericFibreProj (C.levels K₂).structMor
  refine (DN K₁').isQuotient.hom_ext ?_
  rw [← cancel_mono (genericFibreProj (C.levels K₂).structMor)]
  simp only [Category.assoc, genericFibreMap_proj]
  rw [FiniteLevelSystem.proj_transition_assoc, E.fac, reassoc_of% E'.fac,
    FiniteLevelSystem.proj_transition]

/-- **The maps `θE` are compatible.** -/
theorem θE_transition {K₁ K₁' : CompactOpenSubgroup Γ₁} {K₂ K₂' : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (h₁ : K₁'.toSubgroup ≤ K₁.toSubgroup) (h₂ : K₂'.toSubgroup ≤ K₂.toSubgroup) :
    θE I E' ≫ DN.transition h₁ = θE I E := by
  have := E.isOpenImmersion
  rw [← cancel_mono E.j, Category.assoc, j_transition E E' h₁ h₂, θE_j_assoc, θE_j, toLevel,
    toLevel, ← genericFibreMap_comp]
  exact genericFibreMap_congr _ _ (by rw [Category.assoc, FiniteLevelSystem.proj_transition])

theorem map_le_of_embedding {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup :=
  Subgroup.map_le_iff_le_comap.2 (le_of_eq E.comap_eq.symm)

omit I in
theorem map_le_of_embedding' {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup :=
  Subgroup.map_le_iff_le_comap.2 (le_of_eq E.comap_eq.symm)

/-- The chosen embedded level over `K₁`. -/
def emb (K₁ : CompactOpenSubgroup Γ₁) :
    Σ K₂ : CompactOpenSubgroup Γ, GenericLevelEmbedding C ϕ DN ψ K₁ K₂ :=
  open Classical in
  if h : K₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup then
    ⟨(I.embed K₁ _ h).choose, (I.embed K₁ _ h).choose_spec.2.some⟩
  else
    ⟨(I.embed K₁ _ (I.bound K₁).choose_spec).choose,
      (I.embed K₁ _ (I.bound K₁).choose_spec).choose_spec.2.some⟩

/-- Below the base level of `C`, the chosen embedded level is below it too. -/
theorem emb_le (K₁ : CompactOpenSubgroup Γ₁) (h : K₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup) :
    (emb I K₁).1.toSubgroup ≤ C.baseLevel.toSubgroup := by
  classical
  unfold emb; rw [dif_pos h]; exact (I.embed K₁ _ h).choose_spec.1

/-- The maps to the levels of `N`. -/
def θlevel (K₁ : CompactOpenSubgroup Γ₁) : genericModel (C := C) (ψ := ψ) ⟶ (DN K₁).Q :=
  θE I (emb I K₁).2

/-- `θlevel` agrees with `θE` at every embedding. -/
theorem θlevel_eq {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : θlevel I K₁ = θE I E := by
  obtain ⟨K₂'', hle, ⟨E''⟩⟩ := I.embed K₁ ((emb I K₁).1.inf K₂)
    (le_inf (map_le_of_embedding' (emb I K₁).2) (map_le_of_embedding' E))
  have h1 := θE_transition I (emb I K₁).2 E'' le_rfl
    (hle.trans (CompactOpenSubgroup.inf_le_left _ _))
  have h2 := θE_transition I E E'' le_rfl (hle.trans (CompactOpenSubgroup.inf_le_right _ _))
  rw [FiniteLevelSystem.transition_refl, Category.comp_id] at h1 h2
  rw [θlevel, ← h1, h2]

theorem θlevel_transition {K₁ K₁' : CompactOpenSubgroup Γ₁} (h : K₁'.toSubgroup ≤ K₁.toSubgroup) :
    θlevel I K₁' ≫ DN.transition h = θlevel I K₁ := by
  obtain ⟨K₂'', hle, ⟨E''⟩⟩ := I.embed K₁' ((emb I K₁).1.inf (emb I K₁').1)
    (le_inf ((Subgroup.map_mono h).trans (map_le_of_embedding' (emb I K₁).2))
      (map_le_of_embedding' (emb I K₁').2))
  rw [θlevel_eq I E'', θlevel, θE_transition I (emb I K₁).2 E'' h
    (hle.trans (CompactOpenSubgroup.inf_le_left _ _))]

/-- **The map from the generic fibre of the closed piece to `N`.** -/
def θ : genericModel (C := C) (ψ := ψ) ⟶ N :=
  (I.isLimit (θlevel I) fun _ _ h => θlevel_transition I h).exists.choose

@[reassoc (attr := simp)] theorem θ_proj (K₁ : CompactOpenSubgroup Γ₁) :
    θ I ≫ (DN K₁).proj = θlevel I K₁ :=
  (I.isLimit (θlevel I) fun _ _ h => θlevel_transition I h).exists.choose_spec K₁

/-- The lift of `ψ` to the generic fibre of the closed piece. -/
def liftη : N ⟶ genericModel (C := C) (ψ := ψ) :=
  pullback.lift (lift C ψ) sN (by
    show lift C ψ ≫ incl C ψ ≫ C.structureMorphism = _
    rw [lift_incl_assoc]; exact I.liesOver)

@[reassoc (attr := simp)] theorem liftη_proj :
    liftη I ≫ genericFibreProj (structureMorphism C ψ) = lift C ψ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem liftη_struct :
    liftη I ≫ genericFibreStruct (structureMorphism C ψ) = sN := pullback.lift_snd _ _ _

theorem liftη_toLevel {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) : liftη I ≫ toLevel K₂ = (DN K₁).proj ≫ E.j := by
  have := isOpenImmersion_genericFibreProj (C.levels K₂).structMor
  rw [← cancel_mono (genericFibreProj (C.levels K₂).structMor), Category.assoc, toLevel,
    genericFibreMap_proj, liftη_proj_assoc, lift_incl_assoc, Category.assoc, E.fac]

theorem liftη_θlevel (K₁ : CompactOpenSubgroup Γ₁) : liftη I ≫ θlevel I K₁ = (DN K₁).proj := by
  have := (emb I K₁).2.isOpenImmersion
  rw [← cancel_mono (emb I K₁).2.j, Category.assoc, θlevel, θE_j, liftη_toLevel]

/-- **`liftη ≫ θ = 𝟙`.** -/
theorem liftη_θ : liftη I ≫ θ I = 𝟙 N := by
  have hu := I.isLimit (fun K => (DN K).proj) fun _ _ h => FiniteLevelSystem.proj_transition _ h
  exact hu.unique (fun K => by rw [Category.assoc, θ_proj, liftη_θlevel])
    (fun K => Category.id_comp _)

omit I in
theorem hom_ext_model {Z : Scheme.{0}} {a b : Z ⟶ C.model}
    (h : ∀ K : CompactOpenSubgroup Γ, a ≫ (C.levels K).proj = b ≫ (C.levels K).proj) : a = b := by
  have hu := C.isLimitOfLevels (fun K => b ≫ (C.levels K).proj) fun _ _ hK => by
    rw [Category.assoc, FiniteLevelSystem.proj_transition]
  exact hu.unique h (fun _ => rfl)

theorem θ_ψ : θ I ≫ ψ = genericFibreProj (structureMorphism C ψ) ≫ incl C ψ := by
  refine hom_ext_model fun K => ?_
  obtain ⟨K₂, hle, ⟨E⟩⟩ := I.embed (FiniteLevel.InducedQuotient.comapLevel ϕ I.continuous I.proper K)
    K (FiniteLevel.InducedQuotient.comapLevel_map_le ϕ I.continuous I.proper K)
  have := isOpenImmersion_genericFibreProj (C.levels K₂).structMor
  rw [← FiniteLevelSystem.proj_transition _ hle, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc, ← E.fac, θ_proj_assoc, θlevel_eq I E, θE_j_assoc, toLevel,
    genericFibreMap_proj, Category.assoc]

/-- **`θ ≫ liftη = 𝟙`.** -/
theorem θ_liftη : θ I ≫ liftη I = 𝟙 _ := by
  have hgi := genericInclusion_isOpenImmersion O
  refine genericFibre_hom_ext ?_ ?_
  · rw [Category.assoc, liftη_proj, Category.id_comp, ← cancel_mono (incl C ψ), Category.assoc,
      lift_incl, θ_ψ]
  · rw [Category.assoc, liftη_struct, Category.id_comp, ← cancel_mono (genericInclusion O),
      Category.assoc, ← I.liesOver, reassoc_of% (θ_ψ I)]
    exact pullback.condition

/-- **OPEN-9: the generic fibre of the closed piece is `N = Sh(G₁,X₁)/H_{1,p}`.** -/
def genericIso : genericModel (C := C) (ψ := ψ) ≅ N where
  hom := θ I
  inv := liftη I
  hom_inv_id := θ_liftη I
  inv_hom_id := liftη_θ I

end VasiuICM.Va3.ClosedPieceModel
