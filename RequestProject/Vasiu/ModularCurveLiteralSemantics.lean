import RequestProject.Vasiu.ModularCurveLiteralArithmetic
import RequestProject.Vasiu.StandardModularReflexPrimeBase
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import RequestProject.Vasiu.ModularCurveSpecialPoints
import RequestProject.Vasiu.ModularCurveDerivedGroup
import RequestProject.Vasiu.ModularCurveGoodLattice
import RequestProject.Vasiu.ModularCurveShimuraDatum
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.ModularCurveToricTargetHodgeCompatibility
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Vasiu.StandardModularGoodEmbedding
import RequestProject.Vasiu.StandardModularUnramifiedHyperspecial
import RequestProject.Vasiu.TargetMSpine
import RequestProject.Vasiu.ModularCurveSL2FaithfullyFlat

/-!
# Literal Shimura semantics for the modular curve

This module fixes the semantic vocabulary used by the modular `GL₂` candidate.
Its datum type, Shimura-pair predicates, datum maps, adjoint operation, and reflex
field are definitions on the already constructed Hodge morphisms and represented
groups.  In particular, the Shimura boundary supplied to the Target-M residual
carrier below is not chosen by its caller.
-/

namespace VasiuICM
namespace ModularCurveLiteralSemantics

-- The literal datum vocabulary (`Datum`, SV predicates, `boundary`, ...) lives in
-- `ModularCurveLiteralBoundary`; the arithmetic group models and the good-Hodge
-- supplier live in `ModularCurveLiteralArithmetic`.

open ActualShimura ModularCurveToricTargetHodgeCompatibility

/-- The represented modular adjoint datum as an actual semantic object.  This
construction uses the literal SV predicates, represented `PGL₂`, constructed
quotient, and computed reflex-field operation above.  It does not require a
good Hodge cover or the later universal derived-isogeny family. -/
noncomputable def actualAdjointDatum : ActualShimuraDatum where
  boundary := boundary
  group := ModularCurveShimura.adjointGroup
  datum := .adjoint
  isShimuraPair := adjoint_isShimuraPair
  isAdjointAbelianType := adjoint_isAdjointAbelianType

/-- The modular specialization of the public Target-M residual boundary.  Its
Shimura semantics are the fixed construction above; callers choose only the
still-open good-embedding boundary. -/
noncomputable def targetMResidualBoundary
    (E : GoodEmbeddingBoundary) : TargetMResidualBoundary :=
  TargetMResidualBoundary.ofActual actualAdjointDatum E

@[simp] theorem targetMResidualBoundary_shimuraDatum
    (E : GoodEmbeddingBoundary) :
    (targetMResidualBoundary E).shimuraDatum = boundary := rfl

attribute [local instance] integralGL2Hopf rationalGL2Hopf

/-! ## Direct modular preabelian-transfer supplier -/

open CategoryTheory

/-- Construct the preabelian transfer carrier for the distinct modular toric
target while fixing every presently constructed semantic field internally.

The standard `SL₂ → PGL₂` central isogeny is no longer a caller input: it is
the proved theorem `standardDerivedCentralIsogeny`, and callers do not state
the later target-ordered conclusion either.
The remaining explicit inputs include the still-open genuine reductivity
bridge and the R1D/GST canonical-model package.  Rational, adjoint-integral,
and target-integral models and all three level containments are constructed
internally. -/
noncomputable def correctedPreabelianTransferData
    {p : ℕ} {hp : p.Prime}
    (B : ModelGeometryBoundary boundary)
    (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
    (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
    (coverModel : IntegralModelScheme (basePrime p hp).localRing)
    (coverGenericToBaseModel : GenericToModelMap
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
      baseModel.carrier)
    (coverNormalization : coverModel.carrier ⟶ baseModel.carrier)
    (coverNormalization_over :
      coverNormalization ≫ baseModel.structureMorphism =
        coverModel.structureMorphism)
    (coverNormalization_isNormalization :
      SchemeNormalization.IsNormalizationOfIn coverGenericToBaseModel.hom
        coverNormalization)
    (coverModel_proEtale :
      ProEtale.IsVasiuProEtaleCover coverNormalization)
    (coverModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverModel) :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary B where
  hodgeCover := correctedGoodHodgeCoverSourceData five_le_p
  targetGroup := ModularCurveToricTarget.group
  targetDatum := .target
  targetIsShimuraPair := target_isShimuraPair
  targetToBase := ModularCurveToricTarget.toAdjoint
  targetToBase_mapsDatum := targetToAdjoint_mapsDatum
  coverDerivedEmbedding := ModularCurveToricTarget.coverDerivedEmbedding
  coverDerivedEmbedding_isClosedImmersion :=
    ModularCurveToricTarget.coverDerivedEmbedding_surjective
  coverDerivedToBase_isCentralIsogeny :=
    ModularCurveToricTarget.targetCoverDerivedToAdjoint_isCentralIsogeny
      standardDerivedCentralIsogeny
  targetIntegralModel :=
    standardTargetIntegralModel p hp
  targetIntegralModel_isUnramifiedAtP := by
    simpa [IntegralModelAtP.IsUnramified, standardTargetIntegralModel,
      StandardModularUnramifiedHyperspecial.ExactTargetIsUnramifiedAtP] using!
      StandardModularUnramifiedHyperspecial.exactTarget_isUnramifiedAtP p hp
  targetPAdicLevel := fixedTargetPAdicLevel p hp
  targetPAdicLevel_isHyperspecial := by
    rfl
  targetAwayFromPLevel := toricTargetPrimeToPAwayFromPLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetFiniteAdelicLevel := toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToBasePAdicLevelCompatibility := by
    simpa [ModularCurveToricTarget.toAdjoint] using!
      PAdicLevel.mapsTo_comp (fixedTargetPAdicLevel p hp)
        (fixedCoverPAdicLevel p hp)
        (standardModularAdjointPAdicLevel p hp)
        ModularCurveToricTarget.toCover
        GL2Adjoint.adjointQuotient
        (fixedTargetPAdicLevel_mapsTo_cover p hp)
        (standardModularCoverPAdicLevel_mapsTo_adjoint p hp)
  targetToBaseAwayFromPLevelCompatibility :=
    toricTargetPrimeToPAwayFromPLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToBaseFiniteAdelicLevelCompatibility :=
    toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToCover := ModularCurveToricTarget.toCover
  targetToCover_mapsDatum := targetToCover_mapsDatum
  targetToCover_coverDerivedEmbedding_commutes :=
    ModularCurveToricTarget.toCover_comp_coverDerivedEmbedding
  targetToCoverPAdicLevelCompatibility :=
    fixedTargetPAdicLevel_mapsTo_cover p hp
  targetToCoverAwayFromPLevelCompatibility :=
    toricTargetPrimeToPAwayFromPLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToCoverFiniteAdelicLevelCompatibility :=
    toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  toricReflexField_le_adjoint := by
    rw [reflexField_eq_rat]
    change ReflexNumberField.rat.field ≤ ReflexNumberField.rat.field
    exact le_rfl
  baseReflexField_le := le_rfl
  basePrime := basePrime p hp
  baseModel := baseModel
  baseGenericIso := Classical.choose baseModel_isICM
  baseModel_isSmoothIntegralModel :=
    (Classical.choose_spec baseModel_isICM).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec baseModel_isICM).extensionProperty⟩
  baseTower := baseTower
  coverModel := coverModel
  coverGenericToBaseModel := coverGenericToBaseModel
  coverNormalization := coverNormalization
  coverNormalization_over := coverNormalization_over
  coverNormalization_isNormalization := coverNormalization_isNormalization
  coverModel_proEtale := coverModel_proEtale
  coverGenericIso := Classical.choose coverModel_isICM
  coverModel_isSmoothIntegralModel :=
    (Classical.choose_spec coverModel_isICM).toIsSmoothIntegralModel
  coverAllLevel := ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec coverModel_isICM).extensionProperty
  coverAllLevel_healthy := by
    refine ICMGeometry.HealthyRegularTestClass.healthy_of_smooth _ _ ?_
    change AlgebraicGeometry.Smooth (𝟙 _ ≫ _)
    rw [Category.id_comp]
    exact (Classical.choose_spec coverModel_isICM).smooth
  coverAllLevel_integral := by
    change AlgebraicGeometry.IsIntegralHom (𝟙 _)
    infer_instance

end ModularCurveLiteralSemantics
end VasiuICM
