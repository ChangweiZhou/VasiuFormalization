import RequestProject.Conditional.Va3InducedQuotientVia
import RequestProject.Conditional.LevelProjectionProEtale
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Translates of a closed open piece of a full model (Va3 6.2.3, direction 1)

Let `M` be the limit of its finite-level quotients `M/K` (`IsLimitOfLevels`), with finite
transitions and quasi-compact levels below `H₀`, over a quasi-compact base. For a closed open
`U ⊆ M`:

* `exists_level_preimage_eq`: `U = π_K⁻¹(V)` for some level `K ≤ H₀` and open `V ⊆ M/K`
  ([Stacks 01Z4], `exists_preimage_eq`, since `M` is quasi-compact);
* `isClosed_translates`: for every level `K₂`, the union of the `K₂`-translates of `U` is closed
  (it is a finite union of translates of `U`, because `U` is invariant under `K ∩ K₂`);
* `exists_not_mem_translates`: a point outside `U` lies outside the union of the `K`-translates of
  `U` for some level `K ≤ H₀` (the preimages of affine opens of the levels form a basis of `M`,
  Mathlib's `isBasis_preimage_isAffineOpen`).

These are the inputs `hclosed` and `hsep` of `inducedFullModel`, now theorems.
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
  VasiuICM.FiniteLevel.InducedQuotient

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{u}} [CompactSpace S] {f : M ⟶ S} {ρ : HeckeAction Γ f}
  (D : FiniteLevelSystem ρ) {H₀ : CompactOpenSubgroup Γ} (hD : IsSmoothLevelTower D H₀)
  (hlim : IsLimitOfLevels D)

/-- The diagram of levels below `H₀`, as schemes. -/
abbrev levelDiagram := (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram ⋙ Over.forget _

instance levelDiagram_isAffineHom {i j : (HeckeICM.finiteEtaleTowerBelow D hD).Levelᵒᵖ}
    (g : i ⟶ j) : IsAffineHom ((levelDiagram D hD).map g) := by
  have : IsFinite (D.transition (leOfHom g.unop)) := hD.finite _ j.unop.2
  change IsAffineHom (D.transition (leOfHom g.unop))
  infer_instance

instance levelDiagram_compactSpace (i : (HeckeICM.finiteEtaleTowerBelow D hD).Levelᵒᵖ) :
    CompactSpace ((levelDiagram D hD).obj i) := by
  exact @QuasiCompact.compactSpace_of_compactSpace _ _ (D i.unop.1).structMor
    (hD.quasiCompact i.unop.2) _

/-- `M` as the limit of the levels below `H₀`. -/
abbrev levelLimitCone : Cone (levelDiagram D hD) := (Over.forget _).mapCone (levelCone D hD)

theorem levelLimitCone_π (i : (HeckeICM.finiteEtaleTowerBelow D hD).Levelᵒᵖ) :
    (levelLimitCone D hD).π.app i = (D i.unop.1).proj := rfl

include hD hlim in
theorem compactSpace_model : CompactSpace M :=
  Scheme.compactSpace_of_isLimit (levelDiagram D hD) (levelLimitCone D hD)
    (isLimitLevelConeScheme D hD hlim)

include hD hlim in
/-- A closed open piece of `M` is the preimage of an open of some level. -/
theorem exists_level_preimage_eq (U : M.Opens) (hUc : IsClosed (U : Set M)) :
    ∃ K : CompactOpenSubgroup Γ, K.toSubgroup ≤ H₀.toSubgroup ∧
      ∃ V : (D K).Q.Opens, (D K).proj ⁻¹ᵁ V = U := by
  have := compactSpace_model D hD hlim
  obtain ⟨i, V, -, hV⟩ := exists_preimage_eq (levelDiagram D hD) (levelLimitCone D hD)
    (isLimitLevelConeScheme D hD hlim) U hUc.isCompact
  exact ⟨i.unop.1, i.unop.2, V, hV⟩

theorem mem_iff_of_preimage_eq {K : CompactOpenSubgroup Γ} {U : M.Opens} {V : (D K).Q.Opens}
    (hV : (D K).proj ⁻¹ᵁ V = U) {k : Γ} (hk : k ∈ K.toSubgroup) (y : M) :
    (ρ k).toHom.base y ∈ (U : Set M) ↔ y ∈ (U : Set M) := by
  rw [← hV]
  change (D K).proj ((ρ k).toHom y) ∈ V ↔ (D K).proj y ∈ V
  rw [← Scheme.Hom.comp_apply, (D K).isQuotient.invariant k hk]

include hD hlim in
/-- **The union of the `K₂`-translates of a closed open `U` is closed.** -/
theorem isClosed_translates (U : M.Opens) (hUc : IsClosed (U : Set M))
    (K₂ : CompactOpenSubgroup Γ) :
    IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M) := by
  obtain ⟨K, -, V, hV⟩ := exists_level_preimage_eq D hD hlim U hUc
  set H : Subgroup K₂.toSubgroup := (K.inf K₂).toSubgroup.subgroupOf K₂.toSubgroup
  have hHo : IsOpen (H : Set K₂.toSubgroup) :=
    Subgroup.subgroupOf_isOpen _ _ (K.inf K₂).isOpen
  have : CompactSpace K₂.toSubgroup := isCompact_iff_compactSpace.mp K₂.isCompact
  have : Finite (K₂.toSubgroup ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have heq : ((translates ρ U K₂.toSubgroup : M.Opens) : Set M) =
      ⋃ q : K₂.toSubgroup ⧸ H, (ρ ((q.out : K₂.toSubgroup) : Γ)⁻¹).toHom.base ⁻¹' (U : Set M) := by
    ext x
    rw [SetLike.mem_coe, mem_translates, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hkx⟩
      refine ⟨QuotientGroup.mk (⟨k, hk⟩ : K₂.toSubgroup)⁻¹, ?_⟩
      obtain ⟨h, hh⟩ : ∃ h : H, ((QuotientGroup.mk (⟨k, hk⟩ : K₂.toSubgroup)⁻¹ :
          K₂.toSubgroup ⧸ H).out : K₂.toSubgroup) = (⟨k, hk⟩ : K₂.toSubgroup)⁻¹ * h :=
        QuotientGroup.mk_out_eq_mul H _
      have hhK : ((h : K₂.toSubgroup) : Γ) ∈ K.toSubgroup := by
        have := h.2; rw [Subgroup.mem_subgroupOf] at this; exact this.1
      show (ρ _).toHom.base x ∈ (U : Set M)
      rw [hh]
      have : (((⟨k, hk⟩ : K₂.toSubgroup)⁻¹ * h : K₂.toSubgroup) : Γ)⁻¹ =
          ((h : K₂.toSubgroup) : Γ)⁻¹ * k := by simp
      rw [this, map_mul, AutOver.toHom_mul, Scheme.Hom.comp_apply,
        mem_iff_of_preimage_eq D hV (K.toSubgroup.inv_mem hhK)]
      exact hkx
    · rintro ⟨q, hq⟩
      exact ⟨_, K₂.toSubgroup.inv_mem (q.out : K₂.toSubgroup).2, hq⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun q => hUc.preimage (ρ _).toHom.base.hom.continuous

include hD hlim in
/-- **`U` is the intersection of the unions of its translates.** -/
theorem exists_not_mem_translates (U : M.Opens) (hUc : IsClosed (U : Set M)) (x : M)
    (hx : x ∉ (U : Set M)) : ∃ K : CompactOpenSubgroup Γ, K.toSubgroup ≤ H₀.toSubgroup ∧
      x ∉ ((translates ρ U K.toSubgroup : M.Opens) : Set M) := by
  have hb := isBasis_preimage_isAffineOpen (levelDiagram D hD) (levelLimitCone D hD)
    (isLimitLevelConeScheme D hD hlim)
  let W : M.Opens := ⟨(U : Set M)ᶜ, hUc.isOpen_compl⟩
  have hxW : x ∈ W := hx
  obtain ⟨_, ⟨i, V, -, rfl⟩, hxV, hVW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hb hxW
  refine ⟨i.unop.1, i.unop.2, fun hmem => ?_⟩
  obtain ⟨k, hk, hkx⟩ := (mem_translates ρ U _ x).1 hmem
  have hkV : (ρ k).toHom.base x ∈ (levelLimitCone D hD).π.app i ⁻¹ᵁ V := by
    change (D i.unop.1).proj ((ρ k).toHom x) ∈ V
    rw [← Scheme.Hom.comp_apply, (D i.unop.1).isQuotient.invariant k hk]
    exact hxV
  exact hVW hkV hkx

end VasiuICM.FiniteLevel
