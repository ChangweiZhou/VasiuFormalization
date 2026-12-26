import RequestProject.Va3.ClosedPieceGeneric
import RequestProject.Va3.GeometricLevelQuotient
import RequestProject.Va3.LevelProjIntegral
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import RequestProject.Va3.SectionContinuity
import RequestProject.Va3.LevelRegularAll

/-!
# The levels of the closed piece

For a level `K₁` of `Γ₁` with its chosen embedded level `K₂`, `V K₁ ⊆ C.model/K₂` is the open and closed
closure of the image of `N`, and `q K₁ : 𝓜 ⟶ V K₁` the projection. It is `K₁`-invariant, integral,
surjective and injective on sections over affine opens (`q_invariant`, `q_isIntegralHom`,
`q_surjective`, `q_app_injective`): the first four conditions for `q K₁` to be the quotient by `K₁`.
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

/-- The embedded level `K₂` chosen for `K₁`. -/
abbrev lev (K₁ : CompactOpenSubgroup Γ₁) : CompactOpenSubgroup Γ := (emb I K₁).1

/-- **The level `V K₁ ⊆ C.model/K₂`.** -/
def V (K₁ : CompactOpenSubgroup Γ₁) : (C.levels (lev I K₁)).Q.Opens :=
  ⟨Vset C.levels (Set.range ψ.base) (lev I K₁),
    admissible_of_embedding I.finite I.irreducible (emb I K₁).2 (I.surj K₁)⟩

theorem isClosed_V (K₁ : CompactOpenSubgroup Γ₁) :
    IsClosed ((V I K₁ : (C.levels (lev I K₁)).Q.Opens) : Set (C.levels (lev I K₁)).Q) :=
  isClosed_Vset C.levels _ _

instance (K₁ : CompactOpenSubgroup Γ₁) : IsClosedImmersion (V I K₁).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact isClosed_V I K₁)

/-- **The projection `q K₁ : 𝓜 ⟶ V K₁`.** -/
def q (K₁ : CompactOpenSubgroup Γ₁) : model C ψ ⟶ (V I K₁ : Scheme) :=
  IsOpenImmersion.lift (V I K₁).ι (incl C ψ ≫ (C.levels (lev I K₁)).proj) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact incl_proj_mem I (emb I K₁).2 x)

@[reassoc (attr := simp)] theorem q_ι (K₁ : CompactOpenSubgroup Γ₁) :
    q I K₁ ≫ (V I K₁).ι = incl C ψ ≫ (C.levels (lev I K₁)).proj :=
  IsOpenImmersion.lift_fac _ _ _

theorem q_invariant (K₁ : CompactOpenSubgroup Γ₁) :
    ∀ γ ∈ K₁.toSubgroup, ((action I) γ).toHom ≫ q I K₁ = q I K₁ := by
  intro γ hγ
  have hmem : ϕ γ ∈ (lev I K₁).toSubgroup := by
    have : γ ∈ (lev I K₁).toSubgroup.comap ϕ := by rw [(emb I K₁).2.comap_eq]; exact hγ
    exact this
  rw [← cancel_mono (V I K₁).ι, Category.assoc, q_ι, action_incl_assoc,
    (C.levels (lev I K₁)).isQuotient.invariant _ hmem]

instance q_isIntegralHom (K₁ : CompactOpenSubgroup Γ₁) : IsIntegralHom (q I K₁) := by
  have : IsIntegralHom (C.levels (lev I K₁)).proj :=
    isIntegralHom_proj_of_finite C.isLimitOfLevels I.finite _
  have : IsIntegralHom (q I K₁ ≫ (V I K₁).ι) := by rw [q_ι]; infer_instance
  exact IsIntegralHom.of_comp _ (V I K₁).ι

theorem q_surjective (K₁ : CompactOpenSubgroup Γ₁) : Function.Surjective (q I K₁) := by
  have hcl : IsClosed (Set.range (q I K₁).base) := (q I K₁).isClosedMap.isClosed_range
  have hcl' : IsClosed ((V I K₁).ι.base '' Set.range (q I K₁).base) :=
    (V I K₁).ι.isClosedEmbedding.isClosedMap _ hcl
  have hsub : (C.levels (lev I K₁)).proj.base '' Set.range ψ.base ⊆
      (V I K₁).ι.base '' Set.range (q I K₁).base := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨(q I K₁).base ((lift C ψ).base x), ⟨_, rfl⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, q_ι, ← Scheme.Hom.comp_apply,
      lift_incl_assoc]
  have hall : (Vset C.levels (Set.range ψ.base) (lev I K₁)) ⊆
      (V I K₁).ι.base '' Set.range (q I K₁).base := closure_minimal hsub hcl'
  intro v
  have hv : (V I K₁).ι.base v ∈ Vset C.levels (Set.range ψ.base) (lev I K₁) := by
    have : (V I K₁).ι.base v ∈ Set.range (V I K₁).ι.base := ⟨v, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hall hv
  exact ⟨x, (V I K₁).ι.isOpenEmbedding.injective hx⟩

instance (K₁ : CompactOpenSubgroup Γ₁) : IsReduced (V I K₁ : Scheme) := by
  have := (levelRegular_of_finite C I.finite (lev I K₁)).reduced
  infer_instance

theorem q_app_injective (K₁ : CompactOpenSubgroup Γ₁) (W : (V I K₁ : Scheme).Opens) :
    Function.Injective ((q I K₁).app W) := by
  have : Surjective (q I K₁) := ⟨q_surjective I K₁⟩
  have : IsSchemeTheoreticallyDominant (q I K₁) := IsSchemeTheoreticallyDominant.of_isDominant _
  exact (q I K₁).app_injective W

/-- Sections and the action, along the inclusion of the closed piece. -/
theorem appLE_action_incl (γ : Γ₁) (A : C.model.Opens) (B : (model C ψ).Opens)
    (hB : B ≤ incl C ψ ⁻¹ᵁ A) (eB : B ≤ ((action I) γ).toHom ⁻¹ᵁ B)
    (eA : A ≤ (C.action (ϕ γ)).toHom ⁻¹ᵁ A) (x : Γ(C.model, A)) :
    ((action I) γ).toHom.appLE B B eB ((incl C ψ).appLE A B hB x) =
      (incl C ψ).appLE A B hB ((C.action (ϕ γ)).toHom.appLE A A eA x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : Γ(C.model, A) ⟶ Γ(model C ψ, B) => φ x)
    (GeometricQuotient.appLE_congr' (action_incl I γ) _ _ _ _)

/-- The preimage under `q` of an open of `V`, as the preimage of an open of `C.model`. -/
theorem q_preimage (K₁ : CompactOpenSubgroup Γ₁) (W : (V I K₁ : Scheme).Opens) :
    q I K₁ ⁻¹ᵁ W = incl C ψ ⁻¹ᵁ ((C.levels (lev I K₁)).proj ⁻¹ᵁ ((V I K₁).ι ''ᵁ W)) := by
  ext x
  have h : (V I K₁).ι.base ((q I K₁).base x) =
      (C.levels (lev I K₁)).proj.base ((incl C ψ).base x) := by
    exact congrArg (fun φ : model C ψ ⟶ (C.levels (lev I K₁)).Q => φ.base x) (q_ι I K₁)
  change (q I K₁).base x ∈ W ↔ (C.levels (lev I K₁)).proj.base ((incl C ψ).base x) ∈ (V I K₁).ι ''ᵁ W
  rw [← h]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [(V I K₁).ι.isOpenEmbedding.injective hyx] at hy

variable [TotallyDisconnectedSpace Γ₁]

/-- **Open stabilisers** of sections of the closed piece over preimages of affine opens of `V K₁`. -/
theorem q_isOpen_stab (K₁ : CompactOpenSubgroup Γ₁) (W : (V I K₁ : Scheme).Opens)
    (hW : IsAffineOpen W) (b : Γ(model C ψ, q I K₁ ⁻¹ᵁ W)) :
    IsOpen {k : K₁.toSubgroup | InvarianceTransfer.secMap
      (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I K₁)
      (fun k => q_invariant I K₁ k.1 k.2) k W b = b} := by
  set K₂ := lev I K₁
  have hW' : IsAffineOpen ((V I K₁).ι ''ᵁ W) := hW.image_of_isOpenImmersion _
  have : IsIntegralHom (C.levels K₂).proj :=
    isIntegralHom_proj_of_finite C.isLimitOfLevels I.finite _
  set A := (C.levels K₂).proj ⁻¹ᵁ ((V I K₁).ι ''ᵁ W)
  have hA : IsAffineOpen A := hW'.preimage _
  have hBA := q_preimage I K₁ W
  -- `b` comes from a section of `C.model` over `A`
  have hsurj : Function.Surjective ((incl C ψ).appLE A (q I K₁ ⁻¹ᵁ W) hBA.le) := by
    have h := (incl C ψ).app_surjective A hA
    have he : (incl C ψ).appLE A (q I K₁ ⁻¹ᵁ W) hBA.le =
        (incl C ψ).app A ≫ (model C ψ).presheaf.map (eqToHom hBA).op := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
    intro y
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      ((model C ψ).presheaf.map (eqToHom hBA).op)).2 y
    obtain ⟨w, rfl⟩ := h z
    exact ⟨w, by rw [he, CommRingCat.comp_apply]; exact hz⟩
  obtain ⟨b', rfl⟩ := hsurj b
  -- `b'` is fixed by an open subgroup
  have : ∀ {i j : LevelsBelow K₂} (h : i ⟶ j), IsAffineHom ((belowLevelDiagram C.levels K₂).map h) :=
    fun {i j} h => by
      have := I.finite (H := i.1) (H' := j.1) (leOfHom h)
      show IsAffineHom (C.levels.transition (leOfHom h)); infer_instance
  obtain ⟨j, hji, hfix⟩ := exists_level_fixing_section (D := C.levels) (H₀ := K₂)
    C.isLimitOfLevels ⟨K₂, le_rfl⟩ _ hW' (A.topIso.inv b')
  have hfixB : ∀ k (hk : k ∈ j.1.toSubgroup) (e : A ≤ (C.action k).toHom ⁻¹ᵁ A),
      (C.action k).toHom.appLE A A e b' = b' := by
    intro k hk e
    have h1 := hfix k hk
    dsimp only [Scheme.Hom.appTop] at h1
    rw [Scheme.Hom.resLE_app_top] at h1
    simp only [CommRingCat.comp_apply] at h1
    rw [← CommRingCat.comp_apply A.topIso.inv A.topIso.hom, Iso.inv_hom_id,
      CommRingCat.id_apply] at h1
    exact (ConcreteCategory.bijective_of_isIso A.topIso.inv).1 h1
  have : CompactSpace K₁.toSubgroup := isCompact_iff_compactSpace.1 K₁.isCompact'
  let Nj : Subgroup K₁.toSubgroup := (j.1.toSubgroup.comap ϕ).subgroupOf K₁.toSubgroup
  have hN : IsOpen (Nj : Set K₁.toSubgroup) :=
    (j.1.isOpen.preimage I.continuous).preimage continuous_subtypeVal
  have hNS : Nj ≤ SectionContinuity.stab (GeometricLevelQuotient.τ (action I) K₁.toSubgroup)
      (q I K₁) (fun k => q_invariant I K₁ k.1 k.2) (GeometricLevelQuotient.τ_one _ _)
      (GeometricLevelQuotient.τ_mul _ _) W ((incl C ψ).appLE A (q I K₁ ⁻¹ᵁ W) hBA.le b') := by
    intro k hk
    have hk' : ϕ k.1 ∈ j.1.toSubgroup := hk
    have h2 : (C.action (ϕ k.1)).toHom ⁻¹ᵁ A = A := by
      rw [← Scheme.Hom.comp_preimage, (C.levels K₂).isQuotient.invariant _ (hji hk')]
    have eA : A ≤ (C.action (ϕ k.1)).toHom ⁻¹ᵁ A := h2.ge
    show ((action I) k.1).toHom.appLE (q I K₁ ⁻¹ᵁ W) (q I K₁ ⁻¹ᵁ W) _
      ((incl C ψ).appLE A (q I K₁ ⁻¹ᵁ W) hBA.le b') = _
    exact (appLE_action_incl I k.1 A _ hBA.le _ eA b').trans
      (congrArg _ (hfixB _ hk' eA))
  exact Subgroup.isOpen_mono hNS hN

end VasiuICM.Va3.ClosedPieceModel
