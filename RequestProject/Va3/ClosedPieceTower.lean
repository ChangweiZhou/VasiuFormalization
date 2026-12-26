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

end VasiuICM.Va3.ClosedPieceModel
