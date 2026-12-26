import RequestProject.Conditional.Va3InducedFullModel
import RequestProject.Conditional.SourceFaithfulFiniteLevelTransfer
import RequestProject.Conditional.SchemeNormalization
import RequestProject.Foundations.GenericFibreNormalization

/-!
# The source-faithful transfer data of the induced model (Va3 6.2.3; transfer items 3 and 5)

For the full model `C₁ = inducedFullModel' C ϕ U …` of `(G₁,X₁)` on a closed open piece `U` of the full
model `C` of `(G₂,X₂)`, and a level `H ≤ base₁`, the finite quotient `C₁/H` comes with its
comparison `C₁/H → C/K₂`, the inclusion of a closed open piece (`systemPiece`). This file packages it
as `SourceFaithfulFiniteLevelTransferData` (transfer item 5) with the finite generic object taken to
be the generic fibre of `C₁/H` itself, and proves the open and closed immersion properties that
`transferGeometry` takes as hypotheses (transfer item 3). Identifying that generic fibre with
`Sh_{H₁ × H}(G₁, X₁)` is Va3 3.2.15 (open item OPEN-2) and is not done here.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (ϕ : Γ₁ →* Γ) (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
  (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
  (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
    IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup)
  (hϕ : Continuous ϕ)
  (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
  (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
    K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
  (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
    T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
  (hsurj : Surjective (U.ι ≫ C.structureMorphism))

/-- The induced full model, abbreviated. -/
abbrev C₁ : FullPrimeToPSourceConclusion Γ₁ T :=
  inducedFullModel' C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj

/-- The good level of `G₂` carrying the level `H` of `G₁`. -/
abbrev ambientLevel (H : CompactOpenSubgroup Γ₁) : CompactOpenSubgroup Γ :=
  chosen C.action ϕ U hU C.baseLevel base₁ hgood H

/-- The comparison `C₁/H → C/K₂`: inclusion of a closed open piece. -/
def inducedToAmbient (H : CompactOpenSubgroup Γ₁) :
    ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj).levels H).Q ⟶
      (C.levels (ambientLevel C ϕ U hU base₁ hgood H)).Q :=
  Scheme.Opens.ι (X := (C.levels (ambientLevel C ϕ U hU base₁ hgood H)).Q)
    (systemPiece C.action ϕ U hU C.levels C.baseLevel base₁ hgood (isClosed_translates_model C U hUc) H)

theorem inducedToAmbient_isOpenImmersion (H : CompactOpenSubgroup Γ₁) :
    IsOpenImmersion (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
      hsurj H) := by
  exact systemPiece_isOpenImmersion C.action ϕ U hU C.levels C.baseLevel base₁ hgood
    (isClosed_translates_model C U hUc) H

theorem inducedToAmbient_isClosedImmersion (H : CompactOpenSubgroup Γ₁) :
    IsClosedImmersion (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
      hsurj H) :=
  systemPiece_isClosedImmersion C.action ϕ U hU C.levels C.baseLevel base₁ hgood
    (isClosed_translates_model C U hUc) H

theorem inducedToAmbient_over (H : CompactOpenSubgroup Γ₁) :
    inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H ≫
        (C.levels (ambientLevel C ϕ U hU base₁ hgood H)).structMor =
      ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj).levels H).structMor :=
  (system_structMor C.action ϕ U hU C.levels C.baseLevel base₁ hbase hgood
    (isClosed_translates_model C U hUc) H).symm

/-- **Transfer item 5: the source-faithful transfer data of the induced model at `H ≤ base₁`.** -/
def inducedTransferData (H : CompactOpenSubgroup Γ₁) (hH : H.toSubgroup ≤ base₁.toSubgroup) :
    SourceFaithfulFiniteLevelTransferData
      (C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj) H
      (genericFibreStruct ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj).levels H).structMor)
      ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj).genericIso.inv ≫
        genericFibreMap ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
          hsurj).levels H).proj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
          hsurj).levels H).proj_structMor)
      (C.levels (ambientLevel C ϕ U hU base₁ hgood H)).structMor
      (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj).levels H).structMor ≫
        inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H) where
  level_le := hH
  finiteGenericIso := Iso.refl _
  finiteGenericIso_over := by simp
  genericProjection_compat := by simp
  toAmbient := inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H
  toAmbient_over := inducedToAmbient_over C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
    genericDense hsurj H
  toAmbient_generic := by simp

/-- **Transfer items 3 and 5 together**: the geometric output of `transferGeometry` for the
induced model, with the open and closed immersion hypotheses discharged. -/
theorem inducedTransferGeometry (H : CompactOpenSubgroup Γ₁) (hH : H.toSubgroup ≤ base₁.toSubgroup) :
    let C' := C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj
    IsSmoothIntegralModel (C'.levels H).structMor (genericFibreStruct (C'.levels H).structMor)
        (Iso.refl _) ∧
      (LocallyOfFiniteType (C'.levels H).structMor ∧ QuasiCompact (C'.levels H).structMor) ∧
      ProEtale.IsVasiuProEtaleCover (C'.levels H).proj ∧
      HasExtensionProperty T C'.structureMorphism ∧
      IsOpenImmersion (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj H) ∧
      IsClosedImmersion (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
        genericDense hsurj H) :=
  (inducedTransferData C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H
    hH).transferGeometry
    (inducedToAmbient_isOpenImmersion C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
      hsurj H)
    (inducedToAmbient_isClosedImmersion C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
      genericDense hsurj H)

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

/-! ## Transfer item 4: the finite quotient is a normalization in the ambient level

As soon as the finite quotient `C₁/H` is its own normalization in its generic fibre (true for a
smooth scheme over a DVR; the repository proves this only in examples), it is the normalization of
`C/K₂` in that generic fibre, through the closed open comparison (`comp_integral_id`). -/

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

attribute [local instance] inducedToAmbient_isClosedImmersion

theorem inducedLevel_isNormalizationOfIn (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup)
    (hϕ : Continuous ϕ) (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) (H : CompactOpenSubgroup Γ₁)
    [QuasiCompact (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
      genericDense hsurj).levels H).structMor)]
    [QuasiSeparated (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
      genericDense hsurj).levels H).structMor)]
    (hnorm : SchemeNormalization.IsNormalizationOfIn
      (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj).levels H).structMor) (𝟙 _)) :
    SchemeNormalization.IsNormalizationOfIn
      (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj).levels H).structMor ≫
        inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H)
      (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H) := by
  have := inducedToAmbient_isClosedImmersion C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
    genericDense hsurj H
  exact SchemeNormalization.IsNormalizationOfIn.comp_integral_id _ _ hnorm

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

/-! ## Transfer item 4 without the normalization hypothesis

Below the base level the induced finite quotients are smooth over `O`, so over an integrally closed
domain they are their own normalization in their generic fibre
(`smooth_genericFibreProj_isNormalization_id`), and `inducedLevel_isNormalizationOfIn` applies. -/

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel VasiuICM.FiniteLevel.InducedQuotient

variable {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)

attribute [local instance] inducedToAmbient_isClosedImmersion

theorem inducedLevel_isNormalizationOfIn_of_le (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (hgood : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup)
    (hϕ : Continuous ϕ) (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) (H : CompactOpenSubgroup Γ₁)
    (hH : H.toSubgroup ≤ base₁.toSubgroup)
    [QuasiCompact (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
      genericDense hsurj).levels H).structMor)]
    [QuasiSeparated (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase'
      genericDense hsurj).levels H).structMor)] :
    SchemeNormalization.IsNormalizationOfIn
      (genericFibreProj ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
        hsurj).levels H).structMor ≫
        inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H)
      (inducedToAmbient C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj H) :=
  inducedLevel_isNormalizationOfIn C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense
    hsurj H
    (GenericFibreNormalization.smooth_genericFibreProj_isNormalization_id _
      ((C₁ C ϕ U hUc hU base₁ hbase hgood hϕ hprop hbase' genericDense hsurj).smoothTower.smooth hH))

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
