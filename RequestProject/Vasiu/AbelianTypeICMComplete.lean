import RequestProject.Vasiu.HealthySmoothExtension
import RequestProject.Vasiu.TargetMSourceFaithful
import RequestProject.Vasiu.ActualShimuraDatum
import RequestProject.Vasiu.ModularTargetMIndependentGeneric
import RequestProject.Conditional.TransferTargetFromBase
import RequestProject.Conditional.ExtensiblePairExtension

/-!
# Step 10 (Unified 10A + 10B): Abelian-Type Integral Canonical Models

Unifies:
* **Step 10A (Siegel / PEL base integral canonical models)**: full-level `TargetMSourceFaithfulInput`,
  producing `TargetMConclusionSourceFaithful` (full prime-to-`p` EP, inverse-limit universal
  property, and smooth finite-type quotients with all-level EP covers) plus extensible-pair
  extension when `Va3ExtensiblePairDescent` is supplied.
* **Step 10B (Standard Hodge Situations & `GST §8.2.4` / central-isogeny descent)**:
  `CorrectedPreabelianTransferData`, reducing the transfer theorem via
  `Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry` and
  `gst_8_2_4_preabelian_transfer_sourceFaithful_of_geometry` to the base all-level EP cover
  plus finite-level geometry.
* **Milestone M1 (`GL₂`, `p ≥ 5`) unconditional instantiation**: combines
  `VasiuICM.modular_targetMSpine_independentGeneric` and
  `VasiuICM.StandardModularPeriodUniformization.stage_isCanonicalModel` with zero hypotheses.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM
namespace AbelianTypeICMComplete

open ICMGeometry FiniteLevel FullHeckeICM

universe v

/-! ## 1. Unified 10A + 10B input and conclusion -/

/-- **Unified input for Step 10A (Siegel / PEL full-level base) and Step 10B (SHS / `GST §8.2.4`
preabelian transfer).** -/
structure UnifiedAbelianTypeICMInput
    (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (O : Type) [CommRing O] (T : HealthyRegularTestClass O)
    (V : Scheme.{0}) (v : V ⟶ genericBase O)
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S} where
  /-- Step 10A: full-level Siegel / PEL integral canonical model input. -/
  baseInput : TargetMSourceFaithfulInput Γ O T V v
  /-- Step 10B: preabelian / abelian-type transfer datum over a good Hodge cover. -/
  transferData : CorrectedPreabelianTransferData p hp S Lb B
  /-- Generic normality of the target healthy-regular test class. -/
  targetTestGenericallyNormal : NormalizationLifting.IsGenericallyNormalTestClass
    (B.healthyRegularTestClass (S.reflexField transferData.targetDatum)
      transferData.targetPrime)
  /-- Restriction of target test schemes along the arithmetic base map. -/
  restrictTestSchemes : ∀ {Y : Scheme.{0}}
    (fY : Y ⟶ baseScheme transferData.targetPrime.localRing),
    transferData.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
      transferData.baseGenericShimuraVariety.testClass.IsHealthyRegular
        (fY ≫ transferData.arithmeticBaseMap.baseMap)
  /-- All-level EP cover on the base (Siegel / PEL) finite-level model. -/
  baseAllLevelEP : HasAllLevelCoverWithEP
    transferData.baseGenericShimuraVariety.testClass
    transferData.baseModel.structureMorphism
  /-- Remaining finite-level geometric content of `Va3 6.2.3` / `GST §8.2.4`. -/
  transferGeometry :
    ProEtale.IsVasiuProEtaleCover transferData.coverNormalization →
    S.reflexField transferData.hodgeCover.coverDatum =
      S.reflexField transferData.hodgeCover.adjointDatum →
    (S.reflexField transferData.hodgeCover.adjointDatum).field ≤
      (S.reflexField transferData.targetDatum).field →
    transferData.coverDerivedIdentification.IsIsomorphism →
    AffineGroupHopf.Hom.IsCentralIsogeny transferData.derivedIsogeny →
    ∃ (U : Scheme.{0})
      (i : U ⟶ transferData.baseModelOverTargetPrime.carrier)
      (n : (transferData.targetNormalizationModel
        (transferData.targetGenericToBaseChange
          transferData.targetGenericFunctoriality)).carrier ⟶ U),
      IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
        n ≫ i = transferData.targetNormalizationMorphism
          (transferData.targetGenericToBaseChange
            transferData.targetGenericFunctoriality) ∧
        B.IsFiniteLevelModel transferData.targetGroup
          transferData.targetFiniteAdelicLevel transferData.targetDatum
          (S.reflexField transferData.targetDatum) transferData.targetPrime
          (transferData.targetNormalizationModel
            (transferData.targetGenericToBaseChange
              transferData.targetGenericFunctoriality))

/-- **Unified conclusion of Step 10A + 10B.** -/
def UnifiedAbelianTypeICMConclusion
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    {V : Scheme.{0}} {v : V ⟶ genericBase O}
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (I : UnifiedAbelianTypeICMInput Γ O T V v (p := p) (hp := hp) (S := S) (Lb := Lb) (B := B)) :
    Prop :=
  TargetMConclusionSourceFaithful I.baseInput ∧
    (S.reflexField I.transferData.hodgeCover.coverDatum).field ≤
      (S.reflexField I.transferData.targetDatum).field ∧
    ∃ (M₂ : IntegralModelScheme I.transferData.targetPrime.localRing) (U : Scheme.{0})
      (i : U ⟶ I.transferData.baseModelOverTargetPrime.carrier) (n : M₂.carrier ⟶ U)
      (g : GenericToModelMap I.transferData.targetGenericShimuraVariety.carrier
        I.transferData.baseModelOverTargetPrime.carrier),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧
        ProEtale.IsVasiuProEtaleCover n ∧
        SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
        B.IsFiniteLevelOfICM I.transferData.targetGroup
          I.transferData.targetFiniteAdelicLevel I.transferData.targetDatum
          (S.reflexField I.transferData.targetDatum) I.transferData.targetPrime M₂

/-- **Step 10 (Unified 10A + 10B) main theorem.** -/
theorem abelianTypeICM_unified_complete
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    {V : Scheme.{0}} {v : V ⟶ genericBase O}
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (I : UnifiedAbelianTypeICMInput Γ O T V v (p := p) (hp := hp) (S := S) (Lb := Lb) (B := B)) :
    UnifiedAbelianTypeICMConclusion I :=
  ⟨targetMSpine_sourceFaithful I.baseInput,
    gst_8_2_4_preabelian_transfer_sourceFaithful_of_geometry
      I.transferData I.targetTestGenericallyNormal I.restrictTestSchemes
      I.baseAllLevelEP I.transferGeometry⟩

/-- Corollary: the base full-level model always satisfies the extension property against
`smoothTestClass O`. -/
theorem base_hasExtensionProperty_smooth
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    {V : Scheme.{0}} {v : V ⟶ genericBase O}
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (I : UnifiedAbelianTypeICMInput Γ O T V v (p := p) (hp := hp) (S := S) (Lb := Lb) (B := B)) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O)
      I.baseInput.fullTower.modelStructure :=
  hasExtensionProperty_smoothTestClass_of_hasExtensionProperty T
    (targetMSpine_sourceFaithful I.baseInput).1.extensionProperty

/-- Corollary: every sufficiently small finite quotient of the base tower has the
extensible-pair extension property once `Va3ExtensiblePairDescent T` is supplied. -/
theorem base_finite_extensiblePairExtension
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    {V : Scheme.{0}} {v : V ⟶ genericBase O}
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (I : UnifiedAbelianTypeICMInput Γ O T V v (p := p) (hp := hp) (S := S) (Lb := Lb) (B := B))
    (descent : Va3ExtensiblePairDescent T) {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ I.baseInput.fullTower.baseLevel.toSubgroup) :
    HasExtensiblePairExtensionProperty T (I.baseInput.fullTower.levels H).structMor :=
  targetM_finite_extensiblePairExtension I.baseInput descent hH

/-! ## 2. Unconditional instantiation on Milestone M1 (`GL₂`, `p ≥ 5`) -/

section MilestoneM1

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance abelianTypeGL2Topology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance abelianTypeGL2TopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

/-- **Unconditional Milestone M1 integral ICM & smooth extension (`GL₂`, `p ≥ 5`)**
(companion to `VasiuICM.StandardModularPeriodUniformization.stage_isCanonicalModel` in
`ModularCanonicalModelComplete.lean`, separated per `docs/LEAN_4_37_MIGRATION.md`). -/
theorem milestoneM1_GL2_unconditional :
    TargetMConclusionSourceFaithful
        ({ fullTower := modularFullPrimeToPICM p hp hp5 _
              (modularLevelwiseExtension_smooth p hp hp5)
           genericIso := awayOriginalFullIndependentGenericIso p hp hp5
           genericIso_over := awayOriginalFullIndependentGenericIso_over p hp hp5
           genericAction := awayIndependentRationalFullRepresentedAction p hp hp5
           genericIso_equivariant :=
              awayIndependentRationalFullRepresentedAction_equivariant p hp hp5 } :
          TargetMSourceFaithfulInput
            (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
            ((basePrime p hp).localRing) _ (awayIndependentRationalLimitScheme p)
            (awayIndependentRationalGenericStructure p hp hp5)) ∧
      NormalFlatGenericClopenExtensionTheorem
        (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) := by
  haveI : IsDiscreteValuationRing ((basePrime p hp).localRing) :=
    StandardModularIntegralComponentBase.modularBasePrime_discreteValuationRing p hp
  exact ⟨modular_targetMSpine_independentGeneric p hp hp5,
    HealthySmoothExtension.normalFlatGenericClopenExtension_smoothTestClass_unconditional
      ((basePrime p hp).localRing)⟩

end MilestoneM1

end AbelianTypeICMComplete
end VasiuICM

#print axioms VasiuICM.AbelianTypeICMComplete.abelianTypeICM_unified_complete
#print axioms VasiuICM.AbelianTypeICMComplete.base_hasExtensionProperty_smooth
#print axioms VasiuICM.AbelianTypeICMComplete.base_finite_extensiblePairExtension
#print axioms VasiuICM.AbelianTypeICMComplete.milestoneM1_GL2_unconditional
