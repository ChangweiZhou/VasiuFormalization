import RequestProject.Va3.ClosedPieceTower
import RequestProject.Va3.ClopenInterExtension

/-!
# Va3 6.2.3, direction 1: the closed piece is a full model of `Sh(G₁,X₁)/H_{1,p}`

`closedPieceFullModel`: from a full model `C` of `(G₂,X₂)` and the inputs `I` (the levels of the
generic tower `N = Sh(G₁,X₁)/H_{1,p}` embed as open and closed pieces of the generic fibres of the
levels of `C`, Va3 3.2.14/3.2.15 at finite level, and `N` is the limit of its levels), the closed
subscheme `𝓜 ⊆ C.model` cut out by the closures of the images of these levels is a full
prime-to-`p` model of `N`, with generic fibre `N` (OPEN-9, `genericIso`), the action of
`Γ₁ = G₁(𝔸_f^{(p)})` (`genericIso_equivariant`), levels `V K₁` for every compact open `K₁`, smooth
below `base₁`, and the extension property.

This replaces `inducedFullModel_of_shimura`, whose hypothesis that `𝓜` is open in `C.model` fails
in general (OPEN-8, the example `G₂ = G₁ × G_m`). Remaining named inputs besides `I`: `base₁` with
`ϕ(base₁) ≤ H₀`, density of generic fibres of test schemes, and surjectivity of `𝓜 → Spec O`.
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

theorem genericIso_over :
    (genericIso I).hom ≫ sN = genericFibreStruct (structureMorphism C ψ) := by
  change θ I ≫ sN = _
  calc θ I ≫ sN = θ I ≫ liftη I ≫ genericFibreStruct (structureMorphism C ψ) := by
        rw [liftη_struct]
    _ = _ := by rw [← Category.assoc, θ_liftη, Category.id_comp]

theorem liftη_genericFibreMap (γ : Γ₁) :
    liftη I ≫ genericFibreMap ((action I) γ).toHom (AutOver.toHom_over ((action I) γ)) =
      (ρN γ).toHom ≫ liftη I := by
  apply genericFibre_hom_ext
  · rw [Category.assoc, genericFibreMap_proj, liftη_proj_assoc, Category.assoc, liftη_proj]
    exact (lift_action I γ).symm
  · rw [Category.assoc, genericFibreMap_struct, liftη_struct, Category.assoc, liftη_struct]
    exact (AutOver.toHom_over (ρN γ)).symm

/-- **The generic identification `𝓜_L ≅ Sh(G₁,X₁)/H_{1,p}` is `Γ₁`-equivariant** (OPEN-9). -/
theorem genericIso_equivariant (γ : Γ₁) :
    genericFibreMap ((action I) γ).toHom (AutOver.toHom_over ((action I) γ)) ≫ (genericIso I).hom =
      (genericIso I).hom ≫ (ρN γ).toHom := by
  rw [← cancel_epi (genericIso I).inv]
  change liftη I ≫ _ ≫ θ I = liftη I ≫ θ I ≫ _
  rw [reassoc_of% (liftη_genericFibreMap I γ), reassoc_of% (liftη_θ I), liftη_θ, Category.comp_id]

/-- **Va3 6.2.3, direction 1.** -/
def closedPieceFullModel (base₁ : CompactOpenSubgroup Γ₁)
    (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (structureMorphism C ψ)) :
    FullPrimeToPSourceConclusion Γ₁ T where
  model := model C ψ
  structureMorphism := structureMorphism C ψ
  generic := N
  genericStruct := sN
  genericIso := genericIso I
  core :=
    { flat := flat I
      surjective := hsurj
      quasiCompact := by have := C.core.quasiCompact; infer_instance
      genericIso_over := genericIso_over I
      extensionProperty :=
        C.core.extensionProperty.of_clopenInter genericDense (family C ψ) (isClosed_W C.levels _) }
  action := action I
  genericAction := ρN
  genericIso_equivariant := genericIso_equivariant I
  levels := levels I
  baseLevel := base₁
  smoothTower := isSmoothLevelTower_levels I base₁ hbase
  levelPresentation hK :=
    finiteTransitionPresentation_proj_of_le _ (isSmoothLevelTower_levels I base₁ hbase)
      (isLimitOfLevels_levels I) hK
  isLimitOfLevels := isLimitOfLevels_levels I

end VasiuICM.Va3.ClosedPieceModel
