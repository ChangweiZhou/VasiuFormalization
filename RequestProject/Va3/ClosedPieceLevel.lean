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

variable {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
  (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂)

/-- **The level `V K₁ ⊆ C.model/K₂`.** -/
def V : (C.levels (K₂)).Q.Opens :=
  ⟨Vset C.levels (Set.range ψ.base) (K₂),
    admissible_of_embedding I.finite I.irreducible E (I.surj K₁)⟩

theorem isClosed_V :
    IsClosed ((V I E : (C.levels (K₂)).Q.Opens) : Set (C.levels (K₂)).Q) :=
  isClosed_Vset C.levels _ _

instance : IsClosedImmersion (V I E).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact isClosed_V I E)

/-- **The projection `q K₁ : 𝓜 ⟶ V K₁`.** -/
def q : model C ψ ⟶ (V I E : Scheme) :=
  IsOpenImmersion.lift (V I E).ι (incl C ψ ≫ (C.levels (K₂)).proj) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact incl_proj_mem I E x)

@[reassoc (attr := simp)] theorem q_ι :
    q I E ≫ (V I E).ι = incl C ψ ≫ (C.levels (K₂)).proj :=
  IsOpenImmersion.lift_fac _ _ _

theorem q_invariant :
    ∀ γ ∈ K₁.toSubgroup, ((action I) γ).toHom ≫ q I E = q I E := by
  intro γ hγ
  have hmem : ϕ γ ∈ (K₂).toSubgroup := by
    have : γ ∈ (K₂).toSubgroup.comap ϕ := by rw [E.comap_eq]; exact hγ
    exact this
  rw [← cancel_mono (V I E).ι, Category.assoc, q_ι, action_incl_assoc,
    (C.levels (K₂)).isQuotient.invariant _ hmem]

instance q_isIntegralHom : IsIntegralHom (q I E) := by
  have : IsIntegralHom (C.levels (K₂)).proj :=
    isIntegralHom_proj_of_finite C.isLimitOfLevels I.finite _
  have : IsIntegralHom (q I E ≫ (V I E).ι) := by rw [q_ι]; infer_instance
  exact IsIntegralHom.of_comp _ (V I E).ι

theorem q_surjective : Function.Surjective (q I E) := by
  have hcl : IsClosed (Set.range (q I E).base) := (q I E).isClosedMap.isClosed_range
  have hcl' : IsClosed ((V I E).ι.base '' Set.range (q I E).base) :=
    (V I E).ι.isClosedEmbedding.isClosedMap _ hcl
  have hsub : (C.levels (K₂)).proj.base '' Set.range ψ.base ⊆
      (V I E).ι.base '' Set.range (q I E).base := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨(q I E).base ((lift C ψ).base x), ⟨_, rfl⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, q_ι, ← Scheme.Hom.comp_apply,
      lift_incl_assoc]
  have hall : (Vset C.levels (Set.range ψ.base) (K₂)) ⊆
      (V I E).ι.base '' Set.range (q I E).base := closure_minimal hsub hcl'
  intro v
  have hv : (V I E).ι.base v ∈ Vset C.levels (Set.range ψ.base) (K₂) := by
    have : (V I E).ι.base v ∈ Set.range (V I E).ι.base := ⟨v, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hall hv
  exact ⟨x, (V I E).ι.isOpenEmbedding.injective hx⟩

instance : IsReduced (V I E : Scheme) := by
  have := (levelRegular_of_finite C I.finite (K₂)).reduced
  infer_instance

theorem q_app_injective (W : (V I E : Scheme).Opens) :
    Function.Injective ((q I E).app W) := by
  have : Surjective (q I E) := ⟨q_surjective I E⟩
  have : IsSchemeTheoreticallyDominant (q I E) := IsSchemeTheoreticallyDominant.of_isDominant _
  exact (q I E).app_injective W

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
theorem q_preimage (W : (V I E : Scheme).Opens) :
    q I E ⁻¹ᵁ W = incl C ψ ⁻¹ᵁ ((C.levels (K₂)).proj ⁻¹ᵁ ((V I E).ι ''ᵁ W)) := by
  ext x
  have h : (V I E).ι.base ((q I E).base x) =
      (C.levels (K₂)).proj.base ((incl C ψ).base x) := by
    exact congrArg (fun φ : model C ψ ⟶ (C.levels (K₂)).Q => φ.base x) (q_ι I E)
  change (q I E).base x ∈ W ↔ (C.levels (K₂)).proj.base ((incl C ψ).base x) ∈ (V I E).ι ''ᵁ W
  rw [← h]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [(V I E).ι.isOpenEmbedding.injective hyx] at hy

variable [TotallyDisconnectedSpace Γ₁]

/-- **Open stabilisers** of sections of the closed piece over preimages of affine opens of `V K₁`. -/
theorem q_isOpen_stab (W : (V I E : Scheme).Opens)
    (hW : IsAffineOpen W) (b : Γ(model C ψ, q I E ⁻¹ᵁ W)) :
    IsOpen {k : K₁.toSubgroup | InvarianceTransfer.secMap
      (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I E)
      (fun k => q_invariant I E k.1 k.2) k W b = b} := by
  have hW' : IsAffineOpen ((V I E).ι ''ᵁ W) := hW.image_of_isOpenImmersion _
  have : IsIntegralHom (C.levels K₂).proj :=
    isIntegralHom_proj_of_finite C.isLimitOfLevels I.finite _
  set A := (C.levels K₂).proj ⁻¹ᵁ ((V I E).ι ''ᵁ W)
  have hA : IsAffineOpen A := hW'.preimage _
  have hBA := q_preimage I E W
  -- `b` comes from a section of `C.model` over `A`
  have hsurj : Function.Surjective ((incl C ψ).appLE A (q I E ⁻¹ᵁ W) hBA.le) := by
    have h := (incl C ψ).app_surjective A hA
    have he : (incl C ψ).appLE A (q I E ⁻¹ᵁ W) hBA.le =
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
      (q I E) (fun k => q_invariant I E k.1 k.2) (GeometricLevelQuotient.τ_one _ _)
      (GeometricLevelQuotient.τ_mul _ _) W ((incl C ψ).appLE A (q I E ⁻¹ᵁ W) hBA.le b') := by
    intro k hk
    have hk' : ϕ k.1 ∈ j.1.toSubgroup := hk
    have h2 : (C.action (ϕ k.1)).toHom ⁻¹ᵁ A = A := by
      rw [← Scheme.Hom.comp_preimage, (C.levels K₂).isQuotient.invariant _ (hji hk')]
    have eA : A ≤ (C.action (ϕ k.1)).toHom ⁻¹ᵁ A := h2.ge
    show ((action I) k.1).toHom.appLE (q I E ⁻¹ᵁ W) (q I E ⁻¹ᵁ W) _
      ((incl C ψ).appLE A (q I E ⁻¹ᵁ W) hBA.le b') = _
    exact (appLE_action_incl I k.1 A _ hBA.le _ eA b').trans
      (congrArg _ (hfixB _ hk' eA))
  exact Subgroup.isOpen_mono hNS hN

end VasiuICM.Va3.ClosedPieceModel
