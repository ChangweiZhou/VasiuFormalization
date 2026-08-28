import RequestProject.MoonenGoodHodgeCoverClassicalAdjointCore
import RequestProject.Conditional.GSTProEtaleAndDnHApplication

/-!
# Corrected residual preabelian passage

This file separates source, intermediate, and target normalizations in GST
§8.2.4, constructs the good cover through the fixed-semantic classical theorem,
and factors target transfer into the four exact geometric steps used by the
final Lean conjunction.
-/

namespace VasiuICM

universe u

/-- **Corrected source, intermediate, and target data for GST §§8.2.1–8.2.4**
in one fixed Hodge-cover theory. -/
structure CorrectedPreabelianSourceData (T : HodgeCoverTheory.{u}) where
  adjointDatum : AdjointAbelianShimuraDatumAtPrime T
  SourceDatum : Type u
  sourceDatum : SourceDatum
  IntermediateDatum : Type u
  intermediateDatum : IntermediateDatum
  TargetPreabelianDatum : Type u
  targetPreabelianDatum : TargetPreabelianDatum
  SourceNormalization : Type u
  sourceNormalization : SourceNormalization
  TargetNormalization : Type u
  targetNormalization : TargetNormalization
  LevelIndex : Type u
  levelPreorder : Preorder LevelIndex
  levelNonempty : Nonempty LevelIndex
  FiniteLevel : LevelIndex → Type u
  transition : ∀ {i j}, i ≤ j → FiniteLevel j → FiniteLevel i
  IsFiniteEtaleTransition : ∀ {i j}, (i ≤ j) → (FiniteLevel j → FiniteLevel i) → Prop
  IsCompatibleFamily : (∀ {i j}, i ≤ j → FiniteLevel j → FiniteLevel i) → Prop
  IsInverseLimit : SourceNormalization → (LevelIndex → Type u) → Prop
  IsProEtaleSourceNormalization : SourceNormalization → Prop
  IsProEtaleTargetNormalization : TargetNormalization → Prop
  IsOpenClosedTargetMap : SourceNormalization → TargetNormalization → Prop
  LowerIntegralModel : Type u
  lowerIntegralModel : LowerIntegralModel
  IsRegularFormallySmooth : LowerIntegralModel → Prop
  HasSourceExtensionProperty : SourceNormalization → Prop
  IsSourceSmooth : SourceNormalization → Prop
  HasTargetExtensionProperty : TargetNormalization → Prop
  IsTargetSmooth : TargetNormalization → Prop
  IsSourceIntegralCanonicalModel : SourceNormalization → SourceDatum → Prop
  IsTargetIntegralCanonicalModel : TargetNormalization → TargetPreabelianDatum → Prop
  SourceReflexFieldIdentification : Prop
  sourceReflexFieldIdentification : SourceReflexFieldIdentification
  SourceHyperspecialIdentification : Prop
  sourceHyperspecialIdentification : SourceHyperspecialIdentification
  TargetReflexFieldIdentification : Prop
  targetReflexFieldIdentification : TargetReflexFieldIdentification
  TargetHyperspecialIdentification : Prop
  targetHyperspecialIdentification : TargetHyperspecialIdentification

attribute [instance] CorrectedPreabelianSourceData.levelPreorder
attribute [instance] CorrectedPreabelianSourceData.levelNonempty

/-- **Density and purity input for GST §§8.2.1–8.2.2**, concluding finite
étaleness of the actual source-normalization tower. -/
structure GSTActualFiniteLevelSupplierTheorem
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) where
  CanonicalWittLiftDensity : Prop
  ZariskiNagataPurity : Prop
  density : CanonicalWittLiftDensity
  purity : ZariskiNagataPurity
  apply_sourceDerived_chain : CanonicalWittLiftDensity → ZariskiNagataPurity →
    ∀ {i j} (hij : i ≤ j), D.IsFiniteEtaleTransition hij (D.transition hij)

/-- **Standard inverse-limit theorem for the source normalization** used in
GST Corollary 8.2.3. -/
structure FiniteEtaleSystemToProEtaleTheorem
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) where
  finiteLevelsCompatible : D.IsCompatibleFamily D.transition
  normalizationIsInverseLimit : D.IsInverseLimit D.sourceNormalization D.FiniteLevel
  apply_theorem : D.IsCompatibleFamily D.transition →
    (∀ {i j} (hij : i ≤ j), D.IsFiniteEtaleTransition hij (D.transition hij)) →
    D.IsInverseLimit D.sourceNormalization D.FiniteLevel →
    D.IsProEtaleSourceNormalization D.sourceNormalization

/-- **Generic source-normalization descent theorem** of GST Corollary 8.2.3. -/
structure ActualSourceNormalizationDescentTheorems
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) where
  extensionPropertyAscends : D.IsProEtaleSourceNormalization D.sourceNormalization →
    D.HasSourceExtensionProperty D.sourceNormalization
  smoothnessAscends : D.IsRegularFormallySmooth D.lowerIntegralModel →
    D.IsProEtaleSourceNormalization D.sourceNormalization →
    D.IsSourceSmooth D.sourceNormalization
  uniquenessAndGenericIdentification :
    D.HasSourceExtensionProperty D.sourceNormalization →
    D.IsSourceSmooth D.sourceNormalization →
    D.SourceReflexFieldIdentification → D.SourceHyperspecialIdentification →
    D.IsSourceIntegralCanonicalModel D.sourceNormalization D.sourceDatum

/-- Finite étale levels produce the actual source pro-étale normalization. -/
theorem gst_actual_finite_levels_to_pro_etale
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (F : GSTActualFiniteLevelSupplierTheorem D)
    (P : FiniteEtaleSystemToProEtaleTheorem D) :
    D.IsProEtaleSourceNormalization D.sourceNormalization := by
  apply P.apply_theorem P.finiteLevelsCompatible
  · intro i j hij
    exact F.apply_sourceDerived_chain F.density F.purity hij
  · exact P.normalizationIsInverseLimit

/-- **Generic source theorem:** the source normalization is its integral
canonical model.  This conclusion does not mention the final target. -/
theorem source_normalization_is_integralCanonicalModel
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (F : GSTActualFiniteLevelSupplierTheorem D)
    (P : FiniteEtaleSystemToProEtaleTheorem D)
    (S : ActualSourceNormalizationDescentTheorems D)
    (hLower : D.IsRegularFormallySmooth D.lowerIntegralModel) :
    D.IsSourceIntegralCanonicalModel D.sourceNormalization D.sourceDatum := by
  have hp := gst_actual_finite_levels_to_pro_etale D F P
  exact S.uniquenessAndGenericIdentification (S.extensionPropertyAscends hp)
    (S.smoothnessAscends hLower hp) D.sourceReflexFieldIdentification
    D.sourceHyperspecialIdentification

/-- **Actual residual `D_n^H` source objects from GST §8.2.4**, indexed by the
fixed-semantic cover constructed for the actual adjoint datum. -/
structure GSTResidualDnHActualSourceData
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (C : GoodHodgeCoverData T D.adjointDatum) where
  n : ℕ
  n_ge_four : 4 ≤ n
  SourceCenterCondition : Prop
  sourceCenterCondition : SourceCenterCondition
  ReflexFieldCondition : Prop
  reflexFieldCondition : ReflexFieldCondition
  IntermediateHasSameDerivedGroup : D.IntermediateDatum → D.TargetPreabelianDatum → Prop
  intermediateHasSameDerivedGroup :
    IntermediateHasSameDerivedGroup D.intermediateDatum D.targetPreabelianDatum
  CompatibleHyperspecial : Prop
  compatibleHyperspecial : CompatibleHyperspecial

/-- **GST §8.2.4 target normalization theorem:** source ICM plus the actual
residual source objects makes the source-to-target map pro-étale and open-closed. -/
structure TargetNormalizationProEtaleOpenClosedTheorem
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (C : GoodHodgeCoverData T D.adjointDatum)
    (H : GSTResidualDnHActualSourceData D C) where
  apply_theorem : 4 ≤ H.n → 5 ≤ D.adjointDatum.p →
    H.SourceCenterCondition → H.ReflexFieldCondition → H.CompatibleHyperspecial →
    H.IntermediateHasSameDerivedGroup D.intermediateDatum D.targetPreabelianDatum →
    T.IsCentralExtension C.centralExtensionMap →
    D.IsSourceIntegralCanonicalModel D.sourceNormalization D.sourceDatum →
    D.IsProEtaleTargetNormalization D.targetNormalization ∧
      D.IsOpenClosedTargetMap D.sourceNormalization D.targetNormalization

/-- **GST §8.2.4 smoothness ascent:** target smoothness follows from the
actual pro-étale/open-closed target map and source smoothness. -/
structure TargetSmoothOfProEtaleAndSourceSmooth
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) where
  apply_theorem : D.IsProEtaleTargetNormalization D.targetNormalization →
    D.IsOpenClosedTargetMap D.sourceNormalization D.targetNormalization →
    D.IsSourceSmooth D.sourceNormalization → D.IsTargetSmooth D.targetNormalization

/-- **GST §8.2.4 extension-property transfer** along the finite derived
isogeny represented by the constructed cover's central-extension map. -/
structure TargetExtensionPropertyOfFiniteDerivedIsogeny
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (C : GoodHodgeCoverData T D.adjointDatum) where
  apply_theorem : T.IsCentralExtension C.centralExtensionMap →
    D.HasSourceExtensionProperty D.sourceNormalization →
    D.HasTargetExtensionProperty D.targetNormalization

/-- **GST §8.2.4 final ICM recognition** from extension property, smoothness,
reflex-field identification, and hyperspecial compatibility. -/
structure TargetICMOfExtensionSmoothReflexHyperspecial
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) where
  apply_theorem : D.HasTargetExtensionProperty D.targetNormalization →
    D.IsTargetSmooth D.targetNormalization →
    D.TargetReflexFieldIdentification → D.TargetHyperspecialIdentification →
    D.IsTargetIntegralCanonicalModel D.targetNormalization D.targetPreabelianDatum

/-- **Corrected residual target conclusion at `p ≥ 5`.** -/
def CorrectedPreabelianIntegralCanonicalModelConclusion
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T) : Prop :=
  5 ≤ D.adjointDatum.p ∧
    D.IsProEtaleTargetNormalization D.targetNormalization ∧
    D.IsTargetSmooth D.targetNormalization ∧
    D.HasTargetExtensionProperty D.targetNormalization ∧
    D.IsTargetIntegralCanonicalModel D.targetNormalization D.targetPreabelianDatum

/-- **Factored residual target theorem.**  The four target conclusions are
assembled in Lean from four separately indexed GST §8.2.4 interfaces. -/
theorem preabelian_integralCanonicalModel_from_goodCover_p_ge_5
    {T : HodgeCoverTheory.{u}} (D : CorrectedPreabelianSourceData T)
    (C : GoodHodgeCoverData T D.adjointDatum)
    (F : GSTActualFiniteLevelSupplierTheorem D)
    (P : FiniteEtaleSystemToProEtaleTheorem D)
    (S : ActualSourceNormalizationDescentTheorems D)
    (hLower : D.IsRegularFormallySmooth D.lowerIntegralModel)
    (H : GSTResidualDnHActualSourceData D C)
    (N : TargetNormalizationProEtaleOpenClosedTheorem D C H)
    (Sm : TargetSmoothOfProEtaleAndSourceSmooth D)
    (E : TargetExtensionPropertyOfFiniteDerivedIsogeny D C)
    (I : TargetICMOfExtensionSmoothReflexHyperspecial D) :
    CorrectedPreabelianIntegralCanonicalModelConclusion D := by
  have hSourceICM := source_normalization_is_integralCanonicalModel D F P S hLower
  have hSourcePro := gst_actual_finite_levels_to_pro_etale D F P
  have hSourceSmooth := S.smoothnessAscends hLower hSourcePro
  have hSourceExt := S.extensionPropertyAscends hSourcePro
  obtain ⟨hTargetPro, hOpenClosed⟩ := N.apply_theorem H.n_ge_four
    D.adjointDatum.five_le_p H.sourceCenterCondition H.reflexFieldCondition
    H.compatibleHyperspecial H.intermediateHasSameDerivedGroup
    C.centralExtension_spec hSourceICM
  have hTargetSmooth := Sm.apply_theorem hTargetPro hOpenClosed hSourceSmooth
  have hTargetExt := E.apply_theorem C.centralExtension_spec hSourceExt
  have hTargetICM := I.apply_theorem hTargetExt hTargetSmooth
    D.targetReflexFieldIdentification D.targetHyperspecialIdentification
  exact ⟨D.adjointDatum.five_le_p, hTargetPro, hTargetSmooth, hTargetExt, hTargetICM⟩

/-- **Simple-factor corollary of the corrected preabelian endpoint for `p ≥ 5`.**
Its scope is exactly one simple classical adjoint source package.  No arbitrary
cover enters: `goodHodgeCover_simpleClassical` constructs the cover from the
Dynkin-indexed source and standard theorem interfaces, after which the factored
GST transfer is applied. -/
theorem preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5
    (T : HodgeCoverTheory.{u}) (D : CorrectedPreabelianSourceData T)
    (U : ClassicalSourceRepresentationPackage T D.adjointDatum)
    (commonH : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalAdjointHodgeTheorems T D.adjointDatum U
        (constructCommonClassicalCandidate T D.adjointDatum U h))
    (commonR : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalRepresentationTheorems T D.adjointDatum U
        (constructCommonClassicalCandidate T D.adjointDatum U h))
    (commonI : ∀ h : IsCommonClassicalCase U.dynkinType,
      ClassicalIntegralModelTheorems T D.adjointDatum U
        (constructCommonClassicalCandidate T D.adjointDatum U h))
    (commonC : ∀ h : IsCommonClassicalCase U.dynkinType,
      CommonCentralExtensionTheorem T D.adjointDatum U h)
    (aH : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalAdjointHodgeTheorems T D.adjointDatum U
        (constructANontrivialCandidate T D.adjointDatum U h))
    (aR : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalRepresentationTheorems T D.adjointDatum U
        (constructANontrivialCandidate T D.adjointDatum U h))
    (aI : ∀ h : IsANontrivialCase U.dynkinType,
      ClassicalIntegralModelTheorems T D.adjointDatum U
        (constructANontrivialCandidate T D.adjointDatum U h))
    (aC : ∀ h : IsANontrivialCase U.dynkinType,
      ANontrivialCentralExtensionTheorem T D.adjointDatum U h)
    (F : GSTActualFiniteLevelSupplierTheorem D)
    (P : FiniteEtaleSystemToProEtaleTheorem D)
    (S : ActualSourceNormalizationDescentTheorems D)
    (hLower : D.IsRegularFormallySmooth D.lowerIntegralModel)
    (H : GSTResidualDnHActualSourceData D
      (goodHodgeCover_simpleClassical T D.adjointDatum U
        commonH commonR commonI commonC aH aR aI aC))
    (N : TargetNormalizationProEtaleOpenClosedTheorem D
      (goodHodgeCover_simpleClassical T D.adjointDatum U
        commonH commonR commonI commonC aH aR aI aC) H)
    (Sm : TargetSmoothOfProEtaleAndSourceSmooth D)
    (E : TargetExtensionPropertyOfFiniteDerivedIsogeny D
      (goodHodgeCover_simpleClassical T D.adjointDatum U
        commonH commonR commonI commonC aH aR aI aC))
    (I : TargetICMOfExtensionSmoothReflexHyperspecial D) :
    CorrectedPreabelianIntegralCanonicalModelConclusion D :=
  preabelian_integralCanonicalModel_from_goodCover_p_ge_5 D
    (goodHodgeCover_simpleClassical T D.adjointDatum U
      commonH commonR commonI commonC aH aR aI aC)
    F P S hLower H N Sm E I

/-- **General corrected residual preabelian endpoint for `p ≥ 5` over the
formalized classical package.**  The adjoint source is a nonempty finite product
of simple classical factors.  `goodHodgeCover_classicalAdjoint` constructs its
cover from the standard interfaces carried by each leaf of the factorization
and the exact iterated quasi-product interfaces, and the lower-level GST theorem then performs the
residual target passage.  This states only the formalized classical-adjoint
scope; it does not claim all abelian-type data treated in the source. -/
theorem preabelian_integralCanonicalModel_corrected_p_ge_5
    (T : HodgeCoverTheory.{u}) (D : CorrectedPreabelianSourceData T)
    (factorization : ClassicalAdjointFactorization T D.adjointDatum)
    (productTheorems : IteratedHodgeQuasiProductTheoremInterfaces T)
    (F : GSTActualFiniteLevelSupplierTheorem D)
    (P : FiniteEtaleSystemToProEtaleTheorem D)
    (S : ActualSourceNormalizationDescentTheorems D)
    (hLower : D.IsRegularFormallySmooth D.lowerIntegralModel)
    (H : GSTResidualDnHActualSourceData D
      (goodHodgeCover_classicalAdjoint T factorization productTheorems))
    (N : TargetNormalizationProEtaleOpenClosedTheorem D
      (goodHodgeCover_classicalAdjoint T factorization productTheorems) H)
    (Sm : TargetSmoothOfProEtaleAndSourceSmooth D)
    (E : TargetExtensionPropertyOfFiniteDerivedIsogeny D
      (goodHodgeCover_classicalAdjoint T factorization productTheorems))
    (I : TargetICMOfExtensionSmoothReflexHyperspecial D) :
    CorrectedPreabelianIntegralCanonicalModelConclusion D :=
  preabelian_integralCanonicalModel_from_goodCover_p_ge_5 D
    (goodHodgeCover_classicalAdjoint T factorization productTheorems)
    F P S hLower H N Sm E I

end VasiuICM

#print axioms VasiuICM.source_normalization_is_integralCanonicalModel
#print axioms VasiuICM.preabelian_integralCanonicalModel_from_goodCover_p_ge_5
#print axioms VasiuICM.preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5
#print axioms VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5
