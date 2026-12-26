import RequestProject.Va3.ClosedPieceQuotient
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# The tower of the closed piece

* `isLimitOfLevels_levels`: the closed piece `𝓜 ⊆ C.model` is the limit of its levels `V K₁`.
  A compatible family `g K₁ : Z ⟶ V K₁` gives `Z ⟶ C.model/K₂` for every `K₂` through
  `K₁ = ϕ⁻¹ K₂`; the limit map to `C.model` lands in every member of the family cutting out `𝓜`.
* `res`: for embedded levels `K₂' ≤ K₂` the restriction `V' ⟶ V` of the transition of `C`; the
  transitions of the levels of `𝓜` are restrictions up to isomorphism (`transition_eq`), hence
  finite étale below the base level of `C` (`isSmoothLevelTower_levels`).
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPieceModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPiece

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁] [TotallyDisconnectedSpace Γ₁]
  {T : HealthyRegularTestClass O} {C : FullPrimeToPSourceConclusion Γ T}
  {ϕ : Γ₁ →* Γ} {N : Scheme.{0}} {sN : N ⟶ genericBase O} {ρN : HeckeAction Γ₁ sN}
  {DN : FiniteLevelSystem ρN} {ψ : N ⟶ C.model} (I : Inputs C ϕ DN ψ)

include I

/-- The level `ϕ⁻¹ K₂` of `Γ₁`. -/
abbrev cl (K₂ : CompactOpenSubgroup Γ) : CompactOpenSubgroup Γ₁ :=
  FiniteLevel.InducedQuotient.comapLevel ϕ I.continuous I.proper K₂

/-- The map `V (ϕ⁻¹ K₂) ⟶ C.model/K₂`. -/
def dmap (K₂ : CompactOpenSubgroup Γ) : ((levels I) (cl I K₂)).Q ⟶ (C.levels K₂).Q :=
  ((levels I) (cl I K₂)).isQuotient.desc (incl C ψ ≫ (C.levels K₂).proj) (by
    intro γ hγ
    have hγ' : ϕ γ ∈ K₂.toSubgroup := hγ
    rw [← Category.assoc, action_incl, Category.assoc,
      (C.levels K₂).isQuotient.invariant _ hγ'])

@[reassoc (attr := simp)] theorem proj_dmap (K₂ : CompactOpenSubgroup Γ) :
    ((levels I) (cl I K₂)).proj ≫ dmap I K₂ = incl C ψ ≫ (C.levels K₂).proj :=
  FiniteLevelQuotient.isQuotient _ |>.proj_desc _ _

/-- **The closed piece is the limit of its levels.** -/
theorem isLimitOfLevels_levels : IsLimitOfLevels (levels I) := by
  intro Z g hg
  set h : ∀ K₂ : CompactOpenSubgroup Γ, Z ⟶ (C.levels K₂).Q := fun K₂ => g (cl I K₂) ≫ dmap I K₂
  have hh : ∀ ⦃K₂ K₂' : CompactOpenSubgroup Γ⦄ (hle : K₂.toSubgroup ≤ K₂'.toSubgroup),
      h K₂ ≫ C.levels.transition hle = h K₂' := by
    intro K₂ K₂' hle
    have hcl : (cl I K₂).toSubgroup ≤ (cl I K₂').toSubgroup := Subgroup.comap_mono hle
    simp only [h]
    rw [← hg hcl, Category.assoc, Category.assoc]
    congr 1
    apply ((levels I) (cl I K₂)).isQuotient.hom_ext
    rw [proj_dmap_assoc, FiniteLevelSystem.proj_transition_assoc,
      FiniteLevelSystem.proj_transition, proj_dmap]
  obtain ⟨v₀, hv₀, hu₀⟩ := C.isLimitOfLevels h hh
  have hrange : ∀ i, Set.range v₀.base ⊆ (family C ψ i : Set C.model) := by
    rintro i _ ⟨z, rfl⟩
    show (C.levels i.1).proj.base (v₀.base z) ∈ Vset C.levels (Set.range ψ.base) i.1
    have e := congrArg (fun φ : Z ⟶ (C.levels i.1).Q => φ.base z) (hv₀ i.1)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    rw [e]
    obtain ⟨m, hm⟩ := q_surjective I (emb I (cl I i.1)).2 ((g (cl I i.1)).base z)
    show (dmap I i.1).base ((g (cl I i.1)).base z) ∈ _
    rw [← hm]
    have e2 := congrArg (fun φ : model C ψ ⟶ (C.levels i.1).Q => φ.base m) (proj_dmap I i.1)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e2
    change (dmap I i.1).base ((((levels I) (cl I i.1)).proj).base m) ∈ _
    rw [e2]
    exact ClopenInter.range_interι_subset (family C ψ) i (isClosed_W C.levels _ _) ⟨m, rfl⟩
  have hfac : ∀ K₁ : CompactOpenSubgroup Γ₁,
      ClopenInter.lift (family C ψ) v₀ hrange ≫ ((levels I) K₁).proj = g K₁ := by
    intro K₁
    set E := (emb I K₁).2
    set K₂ := (emb I K₁).1
    have hle₁ : (cl I K₂).toSubgroup ≤ K₁.toSubgroup := by
      show K₂.toSubgroup.comap ϕ ≤ _; rw [E.comap_eq]
    have hle₂ : K₁.toSubgroup ≤ (cl I K₂).toSubgroup := by
      show _ ≤ K₂.toSubgroup.comap ϕ; rw [E.comap_eq]
    have ht : (levels I).transition hle₂ ≫ dmap I K₂ = (V I E).ι := by
      apply ((levels I) K₁).isQuotient.hom_ext
      rw [FiniteLevelSystem.proj_transition_assoc, proj_dmap]
      exact (q_ι I E).symm
    change _ ≫ q I E = g K₁
    refine (cancel_mono (V I E).ι).1 ?_
    rw [Category.assoc, q_ι, ← Category.assoc, ClopenInter.lift_interι, hv₀, ← ht]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ dmap I K₂) (hg hle₂))).symm
  refine ⟨ClopenInter.lift (family C ψ) v₀ hrange, hfac, fun v hv => ?_⟩
  apply ClopenInter.lift_unique
  apply hu₀
  intro K₂
  rw [Category.assoc, ← proj_dmap I K₂, ← Category.assoc, hv]

section Res

variable {K₁ K₁' : CompactOpenSubgroup Γ₁} {K₂ K₂' : CompactOpenSubgroup Γ}

/-- **The restriction `V' ⟶ V`** of the transition `C.model/K₂' ⟶ C.model/K₂`. -/
def res (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂') (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂)
    (hle : K₂'.toSubgroup ≤ K₂.toSubgroup) : (V I E' : Scheme) ⟶ (V I E : Scheme) :=
  IsOpenImmersion.lift (V I E).ι ((V I E').ι ≫ C.levels.transition hle) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    obtain ⟨m, rfl⟩ := q_surjective I E' v
    have e := congrArg (fun φ : model C ψ ⟶ (C.levels K₂).Q => φ.base m)
      (show q I E' ≫ (V I E').ι ≫ C.levels.transition hle = incl C ψ ≫ (C.levels K₂).proj by
        rw [q_ι_assoc, FiniteLevelSystem.proj_transition])
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    show ((V I E').ι ≫ C.levels.transition hle).base ((q I E').base m) ∈ _
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [e]
    exact incl_proj_mem I E m)

@[reassoc (attr := simp)] theorem res_ι (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hle : K₂'.toSubgroup ≤ K₂.toSubgroup) :
    res I E' E hle ≫ (V I E).ι = (V I E').ι ≫ C.levels.transition hle :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)] theorem q_res (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hle : K₂'.toSubgroup ≤ K₂.toSubgroup) :
    q I E' ≫ res I E' E hle = q I E := by
  refine (cancel_mono (V I E).ι).1 ?_
  rw [Category.assoc, res_ι, q_ι_assoc, FiniteLevelSystem.proj_transition, q_ι]

theorem res_etale (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hle : K₂'.toSubgroup ≤ K₂.toSubgroup)
    (h : Etale (C.levels.transition hle)) : Etale (res I E' E hle) := by
  have : Etale (res I E' E hle ≫ (V I E).ι) := by rw [res_ι]; infer_instance
  exact Etale.of_comp _ (V I E).ι

theorem res_finite (E' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂')
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hle : K₂'.toSubgroup ≤ K₂.toSubgroup)
    (h : IsFinite (C.levels.transition hle)) : IsFinite (res I E' E hle) := by
  have : IsFinite (res I E' E hle ≫ (V I E).ι) := by rw [res_ι]; infer_instance
  exact IsFinite.of_comp _ (V I E).ι

end Res

/-- **The transitions of the levels of `𝓜` are restrictions, up to an isomorphism.** -/
theorem exists_transition_eq {K₁' K₁ : CompactOpenSubgroup Γ₁} (h : K₁'.toSubgroup ≤ K₁.toSubgroup) :
    ∃ (K₂'' : CompactOpenSubgroup Γ) (E'' : GenericLevelEmbedding C ϕ DN ψ K₁' K₂'')
      (hle : K₂''.toSubgroup ≤ (emb I K₁).1.toSubgroup) (s : ((levels I) K₁').Q ⟶ (V I E'' : Scheme)),
      IsIso s ∧ (levels I).transition h = s ≫ res I E'' (emb I K₁).2 hle := by
  have hm₁ : K₁'.toSubgroup.map ϕ ≤ (emb I K₁').1.toSubgroup := by
    rw [Subgroup.map_le_iff_le_comap, (emb I K₁').2.comap_eq]
  have hm₂ : K₁'.toSubgroup.map ϕ ≤ (emb I K₁).1.toSubgroup := by
    rw [Subgroup.map_le_iff_le_comap, (emb I K₁).2.comap_eq]; exact h
  obtain ⟨K₂'', hle, ⟨E''⟩⟩ := I.embed K₁' ((emb I K₁').1.inf (emb I K₁).1) (le_inf hm₁ hm₂)
  have hle₁ : K₂''.toSubgroup ≤ (emb I K₁').1.toSubgroup :=
    hle.trans (CompactOpenSubgroup.inf_le_left _ _)
  have hle₂ : K₂''.toSubgroup ≤ (emb I K₁).1.toSubgroup :=
    hle.trans (CompactOpenSubgroup.inf_le_right _ _)
  let s : ((levels I) K₁').Q ⟶ (V I E'' : Scheme) :=
    ((levels I) K₁').isQuotient.desc (q I E'') (q_invariant I E'')
  have hs : q I (emb I K₁').2 ≫ s = q I E'' := ((levels I) K₁').isQuotient.proj_desc _ _
  refine ⟨K₂'', E'', hle₂, s, ⟨res I E'' (emb I K₁').2 hle₁, ?_, ?_⟩, ?_⟩
  · apply ((levels I) K₁').isQuotient.hom_ext
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ res I E'' (emb I K₁').2 hle₁) hs).trans
      ((q_res I _ _ _).trans (Category.comp_id _).symm))
  · apply (isFiniteLevelQuotient_q I E'').hom_ext
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (q_res I _ _ hle₁)).trans
      (hs.trans (Category.comp_id _).symm))
  · apply ((levels I) K₁').isQuotient.hom_ext
    rw [FiniteLevelSystem.proj_transition]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ res I E'' (emb I K₁).2 hle₂) hs).trans
      (q_res I _ _ _))).symm

/-- The structure morphism of a level of `𝓜` is the restriction of that of `C`. -/
theorem structMor_levels (K₁ : CompactOpenSubgroup Γ₁) :
    ((levels I) K₁).structMor = (V I (emb I K₁).2).ι ≫ (C.levels (emb I K₁).1).structMor := by
  apply ((levels I) K₁).isQuotient.hom_ext
  rw [FiniteLevelQuotient.proj_structMor]
  change structureMorphism C ψ = q I (emb I K₁).2 ≫ _
  rw [q_ι_assoc, FiniteLevelQuotient.proj_structMor]

/-- **Below `base₁` the levels of `𝓜` are smooth of finite type, with finite étale surjective
transitions**, for `ϕ(base₁) ≤ H₀`. -/
theorem isSmoothLevelTower_levels (base₁ : CompactOpenSubgroup Γ₁)
    (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup) :
    IsSmoothLevelTower (levels I) base₁ where
  smooth K hK := by
    have hl := emb_le I K ((Subgroup.map_mono hK).trans hbase)
    have := C.smoothTower.smooth hl
    rw [structMor_levels]; infer_instance
  locallyOfFiniteType K hK := by
    have hl := emb_le I K ((Subgroup.map_mono hK).trans hbase)
    have := C.smoothTower.locallyOfFiniteType hl
    rw [structMor_levels]; infer_instance
  quasiCompact K hK := by
    have hl := emb_le I K ((Subgroup.map_mono hK).trans hbase)
    have := C.smoothTower.quasiCompact hl
    rw [structMor_levels]; infer_instance
  etale K₁' K₁ h hK := by
    have hl := emb_le I K₁ ((Subgroup.map_mono hK).trans hbase)
    obtain ⟨K₂'', E'', hle, s, hs, he⟩ := exists_transition_eq I h
    have := res_etale I E'' (emb I K₁).2 hle (C.smoothTower.etale hle hl)
    rw [he]; infer_instance
  finite K₁' K₁ h hK := by
    have hl := emb_le I K₁ ((Subgroup.map_mono hK).trans hbase)
    obtain ⟨K₂'', E'', hle, s, hs, he⟩ := exists_transition_eq I h
    have := res_finite I E'' (emb I K₁).2 hle (C.smoothTower.finite hle hl)
    rw [he]; infer_instance
  surjective K₁' K₁ h _ := by
    refine ⟨fun y => ?_⟩
    obtain ⟨m, rfl⟩ := q_surjective I (emb I K₁).2 y
    refine ⟨(q I (emb I K₁').2).base m, ?_⟩
    have e := congrArg (fun φ : model C ψ ⟶ ((levels I) K₁).Q => φ.base m)
      ((levels I).proj_transition h)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    exact e

end VasiuICM.Va3.ClosedPieceModel
