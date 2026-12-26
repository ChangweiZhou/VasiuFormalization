import RequestProject.Va3.ClosedPieceGeneric
import RequestProject.Va3.GeometricLevelQuotient
import RequestProject.Va3.LevelProjIntegral
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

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

end VasiuICM.Va3.ClosedPieceModel
