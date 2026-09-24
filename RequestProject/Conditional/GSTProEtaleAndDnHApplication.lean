import RequestProject.Conditional.GSTCanonicalLiftDensitySupplier
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# GST Corollary 8.2.3 and §8.2.4: source-level assemblies

These interfaces keep the finite-level étale theorem separate from the inverse
system, quotient, extension-property, and residual-case application.
-/

namespace VasiuICM.Conditional

universe u

open AlgebraicGeometry CategoryTheory

/-- The compatibility data of the finite levels, extracted from the actual
over-base and functoriality fields of a GST/Va3 finite étale tower. -/
def GSTFiniteLevelsCompatible (Y : Scheme.{u})
    (T : ProEtale.FiniteEtaleTower Y) : Prop :=
  (∀ {i j : T.Level} (h : i ≤ j), T.transition h ≫ T.toBase i = T.toBase j) ∧
  (∀ i : T.Level, T.transition (le_refl i) = 𝟙 (T.obj i)) ∧
  (∀ {i j k : T.Level} (hij : i ≤ j) (hjk : j ≤ k),
    T.transition hjk ≫ T.transition hij = T.transition (le_trans hij hjk))

theorem GSTFiniteLevelsCompatible.of_tower
    {Y : Scheme.{u}} (T : ProEtale.FiniteEtaleTower Y) :
    GSTFiniteLevelsCompatible Y T :=
  ⟨fun h => T.transition_over h, T.transition_id, fun hij hjk =>
    T.transition_comp hij hjk⟩

/-- The actual finite-transition predicate extracted from a concrete GST/Va3
finite-level tower. -/
def GSTFiniteTransitionData (Y : Scheme.{u})
    (T : ProEtale.FiniteEtaleTower Y) : Prop :=
  ∀ {i j : T.Level} (h : i ≤ j),
    Etale (T.transition h) ∧ Surjective (T.transition h)

theorem GSTFiniteTransitionData.of_tower
    {Y : Scheme.{u}} (T : ProEtale.FiniteEtaleTower Y) :
  GSTFiniteTransitionData Y T := by
  intro i j h
  exact ⟨inferInstance, inferInstance⟩

/-- **Theorem-sized hypotheses of GST Corollary 8.2.3.**  The parameters and
fields correspond to distinct source sentences: compatibility of finite levels,
finite étaleness of transitions, identification of the normalization with their
inverse limit, regular/formally smooth lower model, ascent of the extension
property, and existence/smoothness of finite-level quotients. -/
structure GSTProEtaleSystemData
    (FiniteLevelsCompatible EveryFiniteTransitionFiniteEtale
      NormalizationIsInverseLimit LowerRegularFormallySmooth
      ExtensionPropertyAscends FiniteLevelQuotientsExist
      FiniteLevelQuotientsSmoothFiniteType : Prop) where
  /-- GST 8.2.3: the finite levels form a compatible inverse system. -/
  finiteLevelsCompatible : FiniteLevelsCompatible
  /-- GST 8.2.3: each finite transition is finite étale. -/
  everyFiniteTransitionFiniteEtale : EveryFiniteTransitionFiniteEtale
  /-- GST 8.2.3: the normalization is the inverse limit of the finite levels. -/
  normalizationIsInverseLimit : NormalizationIsInverseLimit
  /-- GST 8.2.3: the lower model is regular and formally smooth. -/
  lowerRegularFormallySmooth : LowerRegularFormallySmooth
  /-- GST 8.2.3: the extension property ascends along the pro-étale cover. -/
  extensionPropertyAscends : ExtensionPropertyAscends
  /-- GST 8.2.3: the compact-open finite-level quotients exist. -/
  finiteLevelQuotientsExist : FiniteLevelQuotientsExist
  /-- GST 8.2.3: those quotients are smooth and of finite type. -/
  finiteLevelQuotientsSmoothFiniteType : FiniteLevelQuotientsSmoothFiniteType

namespace GSTProEtaleSystemData

/-- Build the GST 8.2.3 system input from an actual finite étale tower.
The transition condition is derived from the tower carrier; the normalization,
regularity, extension-property, and finite-level quotient inputs remain the
separate source obligations that the tower alone cannot establish. -/
def of_tower
    {Y : Scheme.{u}} (T : ProEtale.FiniteEtaleTower Y)
    {NormalizationIsInverseLimit
      LowerRegularFormallySmooth ExtensionPropertyAscends
      FiniteLevelQuotientsExist FiniteLevelQuotientsSmoothFiniteType : Prop}
    (normalizationIsInverseLimit : NormalizationIsInverseLimit)
    (lowerRegularFormallySmooth : LowerRegularFormallySmooth)
    (extensionPropertyAscends : ExtensionPropertyAscends)
    (finiteLevelQuotientsExist : FiniteLevelQuotientsExist)
    (finiteLevelQuotientsSmoothFiniteType : FiniteLevelQuotientsSmoothFiniteType) :
    GSTProEtaleSystemData (GSTFiniteLevelsCompatible Y T) (GSTFiniteTransitionData Y T)
      NormalizationIsInverseLimit LowerRegularFormallySmooth
      ExtensionPropertyAscends FiniteLevelQuotientsExist
      FiniteLevelQuotientsSmoothFiniteType where
  finiteLevelsCompatible := GSTFiniteLevelsCompatible.of_tower T
  everyFiniteTransitionFiniteEtale := GSTFiniteTransitionData.of_tower T
  normalizationIsInverseLimit := normalizationIsInverseLimit
  lowerRegularFormallySmooth := lowerRegularFormallySmooth
  extensionPropertyAscends := extensionPropertyAscends
  finiteLevelQuotientsExist := finiteLevelQuotientsExist
  finiteLevelQuotientsSmoothFiniteType := finiteLevelQuotientsSmoothFiniteType

end GSTProEtaleSystemData

/-- **Propositional shape of the conclusion of GST Corollary 8.2.3** (a conjunction of
bare `Prop` parameters, not the scheme-level statement). -/
def GSTCorollary823Conclusion
    (NormalizationProEtale UpperRegularFormallySmooth ExtensionProperty
      SmoothFiniteTypeQuotients IsIntegralCanonicalModel : Prop) : Prop :=
  NormalizationProEtale ∧ UpperRegularFormallySmooth ∧ ExtensionProperty ∧
    SmoothFiniteTypeQuotients ∧ IsIntegralCanonicalModel

/-- **Propositional skeleton of GST Corollary 8.2.3 — not its statement.**  All
thirteen parameters are bare `Prop`s and the proof is modus ponens along the supplied
implications (audit N03 of `VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`); nothing here is
about schemes.  The implication parameters name the standard inverse-limit, smoothness,
quotient, and extension-property steps.  This deliberately does not identify one finite
étale algebra with the whole pro-étale Shimura tower. -/
theorem gst_corollary_8_2_3
    {FiniteLevelsCompatible EveryFiniteTransitionFiniteEtale
      NormalizationIsInverseLimit LowerRegularFormallySmooth
      ExtensionPropertyAscends FiniteLevelQuotientsExist
      FiniteLevelQuotientsSmoothFiniteType NormalizationProEtale
      UpperRegularFormallySmooth ExtensionProperty SmoothFiniteTypeQuotients
      IsIntegralCanonicalModel : Prop}
    (D : GSTProEtaleSystemData FiniteLevelsCompatible
      EveryFiniteTransitionFiniteEtale NormalizationIsInverseLimit
      LowerRegularFormallySmooth ExtensionPropertyAscends
      FiniteLevelQuotientsExist FiniteLevelQuotientsSmoothFiniteType)
    (proEtale_of_system : FiniteLevelsCompatible →
      EveryFiniteTransitionFiniteEtale → NormalizationIsInverseLimit →
      NormalizationProEtale)
    (regularSmooth_of_proEtale : LowerRegularFormallySmooth →
      NormalizationProEtale → UpperRegularFormallySmooth)
    (extension_of_ascent : ExtensionPropertyAscends → ExtensionProperty)
    (quotients_of_finiteLevel : FiniteLevelQuotientsExist →
      FiniteLevelQuotientsSmoothFiniteType → SmoothFiniteTypeQuotients)
    (integralModel_of_properties : NormalizationProEtale →
      UpperRegularFormallySmooth → ExtensionProperty →
      SmoothFiniteTypeQuotients → IsIntegralCanonicalModel) :
    GSTCorollary823Conclusion NormalizationProEtale UpperRegularFormallySmooth
      ExtensionProperty SmoothFiniteTypeQuotients IsIntegralCanonicalModel := by
  have hp := proEtale_of_system D.finiteLevelsCompatible
    D.everyFiniteTransitionFiniteEtale D.normalizationIsInverseLimit
  have hs := regularSmooth_of_proEtale D.lowerRegularFormallySmooth hp
  have he := extension_of_ascent D.extensionPropertyAscends
  have hq := quotients_of_finiteLevel D.finiteLevelQuotientsExist
    D.finiteLevelQuotientsSmoothFiniteType
  exact ⟨hp, hs, he, hq, integralModel_of_properties hp hs he hq⟩

/-- GST Corollary 8.2.3 with the finite-level compatibility and transition
conditions supplied by one actual finite étale tower. -/
theorem gst_corollary_8_2_3_of_tower
    {Y : Scheme.{u}} (T : ProEtale.FiniteEtaleTower Y)
    {NormalizationIsInverseLimit LowerRegularFormallySmooth
      ExtensionPropertyAscends FiniteLevelQuotientsExist
      FiniteLevelQuotientsSmoothFiniteType NormalizationProEtale
      UpperRegularFormallySmooth ExtensionProperty SmoothFiniteTypeQuotients
      IsIntegralCanonicalModel : Prop}
    (normalizationIsInverseLimit : NormalizationIsInverseLimit)
    (lowerRegularFormallySmooth : LowerRegularFormallySmooth)
    (extensionPropertyAscends : ExtensionPropertyAscends)
    (finiteLevelQuotientsExist : FiniteLevelQuotientsExist)
    (finiteLevelQuotientsSmoothFiniteType : FiniteLevelQuotientsSmoothFiniteType)
    (proEtale_of_system : GSTFiniteLevelsCompatible Y T →
      GSTFiniteTransitionData Y T → NormalizationIsInverseLimit →
      NormalizationProEtale)
    (regularSmooth_of_proEtale : LowerRegularFormallySmooth →
      NormalizationProEtale → UpperRegularFormallySmooth)
    (extension_of_ascent : ExtensionPropertyAscends → ExtensionProperty)
    (quotients_of_finiteLevel : FiniteLevelQuotientsExist →
      FiniteLevelQuotientsSmoothFiniteType → SmoothFiniteTypeQuotients)
    (integralModel_of_properties : NormalizationProEtale →
      UpperRegularFormallySmooth → ExtensionProperty →
      SmoothFiniteTypeQuotients → IsIntegralCanonicalModel) :
    GSTCorollary823Conclusion NormalizationProEtale UpperRegularFormallySmooth
      ExtensionProperty SmoothFiniteTypeQuotients IsIntegralCanonicalModel :=
  gst_corollary_8_2_3
    (GSTProEtaleSystemData.of_tower T normalizationIsInverseLimit
      lowerRegularFormallySmooth extensionPropertyAscends
      finiteLevelQuotientsExist finiteLevelQuotientsSmoothFiniteType)
    proEtale_of_system regularSmooth_of_proEtale extension_of_ascent
    quotients_of_finiteLevel integralModel_of_properties

/-- The inverse-limit clause of GST §8.2.3 extracted from an actual Vasiu
pro-étale cover datum. -/
def GSTNormalizationIsInverseLimit
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (D : ProEtale.VasiuProEtaleCoverData f) : Prop :=
  Nonempty (CategoryTheory.Limits.IsLimit D.realization.cone)

theorem GSTNormalizationIsInverseLimit.of_coverData
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (D : ProEtale.VasiuProEtaleCoverData f) :
    GSTNormalizationIsInverseLimit D :=
  ⟨D.realization.isLimit⟩

/-- GST Corollary 8.2.3 from an actual pro-étale cover datum.  The finite
levels, their compatibility, the inverse-limit realization, and the
pro-étale cover are all supplied by the concrete carrier; only the remaining
regularity, extension-property, quotient, and ICM-recognition steps remain
as source obligations. -/
theorem gst_corollary_8_2_3_of_coverData
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (D : ProEtale.VasiuProEtaleCoverData f)
    {LowerRegularFormallySmooth ExtensionPropertyAscends
      FiniteLevelQuotientsExist FiniteLevelQuotientsSmoothFiniteType
      UpperRegularFormallySmooth ExtensionProperty SmoothFiniteTypeQuotients
      IsIntegralCanonicalModel : Prop}
    (lowerRegularFormallySmooth : LowerRegularFormallySmooth)
    (extensionPropertyAscends : ExtensionPropertyAscends)
    (finiteLevelQuotientsExist : FiniteLevelQuotientsExist)
    (finiteLevelQuotientsSmoothFiniteType : FiniteLevelQuotientsSmoothFiniteType)
    (regularSmooth_of_proEtale : LowerRegularFormallySmooth →
      ProEtale.IsVasiuProEtaleCover f → UpperRegularFormallySmooth)
    (extension_of_ascent : ExtensionPropertyAscends → ExtensionProperty)
    (quotients_of_finiteLevel : FiniteLevelQuotientsExist →
      FiniteLevelQuotientsSmoothFiniteType → SmoothFiniteTypeQuotients)
    (integralModel_of_properties : ProEtale.IsVasiuProEtaleCover f →
      UpperRegularFormallySmooth → ExtensionProperty →
      SmoothFiniteTypeQuotients → IsIntegralCanonicalModel) :
    GSTCorollary823Conclusion (ProEtale.IsVasiuProEtaleCover f)
      UpperRegularFormallySmooth ExtensionProperty SmoothFiniteTypeQuotients
      IsIntegralCanonicalModel :=
  gst_corollary_8_2_3_of_tower D.tower
    (GSTNormalizationIsInverseLimit.of_coverData D)
    lowerRegularFormallySmooth extensionPropertyAscends
    finiteLevelQuotientsExist finiteLevelQuotientsSmoothFiniteType
    (fun _ _ _ => ⟨D⟩)
    regularSmooth_of_proEtale extension_of_ascent quotients_of_finiteLevel
    integralModel_of_properties

/-- **Source-specific group-theoretic input in GST §8.2.4.**  For the given
finite map with derived isogeny and compatible hyperspecial subgroups, this is
the existence of the intermediate datum with the same derived group. -/
structure GST824IntermediateDatum
    (FiniteMapWithDerivedIsogeny CompatibleHyperspecialSubgroups
      IntermediateDatumExists IntermediateHasSameDerivedGroup : Prop) where
  /-- GST 8.2.4 starts from a finite map with derived isogeny. -/
  finiteMapWithDerivedIsogeny : FiniteMapWithDerivedIsogeny
  /-- GST 8.2.4 assumes compatible hyperspecial subgroups at `p`. -/
  compatibleHyperspecialSubgroups : CompatibleHyperspecialSubgroups
  /-- GST 8.2.4 uses the existence of the intermediate Shimura datum. -/
  intermediateDatumExists : IntermediateDatumExists
  /-- GST 8.2.4 chooses it with the same derived group as the target. -/
  intermediateHasSameDerivedGroup : IntermediateHasSameDerivedGroup

/-- **Narrow conclusion of GST §8.2.4.**  The range is exactly residual `D_n^H`,
`n ≥ 4`, in residue characteristic at least five. -/
def GSTResidualDnHCompletion (n p : ℕ)
    (TargetNormalizationProEtaleOpenClosed TargetIsIntegralCanonicalModel : Prop) : Prop :=
  4 ≤ n ∧ 5 ≤ p ∧ TargetNormalizationProEtaleOpenClosed ∧
    TargetIsIntegralCanonicalModel

/-- **GST §8.2.4 application.**  Corollary 8.2.3 supplies the intermediate
integral canonical model; the separate normalization/descent input transfers it
to the target datum.  No claim for arbitrary preabelian data is made. -/
theorem gst_section_8_2_4_residual_DnH
    {FiniteMapWithDerivedIsogeny CompatibleHyperspecialSubgroups
      IntermediateDatumExists IntermediateHasSameDerivedGroup
      IntermediateIsIntegralCanonicalModel TargetNormalizationProEtaleOpenClosed
      TargetIsIntegralCanonicalModel : Prop}
    (n p : ℕ) (hn : 4 ≤ n) (hp : 5 ≤ p)
    (I : GST824IntermediateDatum FiniteMapWithDerivedIsogeny
      CompatibleHyperspecialSubgroups IntermediateDatumExists
      IntermediateHasSameDerivedGroup)
    (intermediateFromCorollary823 : IntermediateIsIntegralCanonicalModel)
    (targetFromIntermediate : IntermediateDatumExists →
      IntermediateHasSameDerivedGroup → IntermediateIsIntegralCanonicalModel →
      TargetNormalizationProEtaleOpenClosed ∧ TargetIsIntegralCanonicalModel) :
    GSTResidualDnHCompletion n p TargetNormalizationProEtaleOpenClosed
      TargetIsIntegralCanonicalModel := by
  obtain ⟨hpro, hicm⟩ := targetFromIntermediate I.intermediateDatumExists
    I.intermediateHasSameDerivedGroup intermediateFromCorollary823
  exact ⟨hn, hp, hpro, hicm⟩

end VasiuICM.Conditional
