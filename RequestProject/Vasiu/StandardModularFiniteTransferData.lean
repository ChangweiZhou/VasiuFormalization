import RequestProject.Vasiu.ModularCurveLiteralArithmetic

/-! Actual modular transfer constructor with finite geometry and supplied genuine
all-level covers. No finite EP, full Smooth, or old ICM conversion occurs.
All arithmetic group/level fields are the existing concrete modular fields.
This is a constructor conditional on the displayed geometric leaves, not their construction. -/
noncomputable section
namespace VasiuICM.ModularCurveLiteralSemantics
open CategoryTheory AlgebraicGeometry

-- The original constructor was elaborated under these two literal local Hopf
-- instances. Reinstall the same instances after the declaration-only split;
-- their names are fresh to avoid redeclaring constants from Arithmetic.
noncomputable local instance finiteTransferIntegralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance finiteTransferRationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable def correctedPreabelianFiniteTransferData
    {p : ℕ} {hp : p.Prime}
    (B : ModelGeometryBoundary boundary)
    (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseIso : ICMGeometry.genericFibre baseModel.structureMorphism ≅ (B.genericShimuraVariety ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier)
    (baseGeometry : ICMGeometry.IsSmoothIntegralModel baseModel.structureMorphism
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism baseIso)
    (baseAllLevel : ICMGeometry.AllLevelCoverWithEP (B.genericShimuraVariety ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass baseModel.structureMorphism)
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
    (coverIso : ICMGeometry.genericFibre coverModel.structureMorphism ≅ (B.genericShimuraVariety ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier)
    (coverGeometry : ICMGeometry.IsSmoothIntegralModel coverModel.structureMorphism
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism coverIso)
    (coverAllLevel : ICMGeometry.AllLevelCoverWithEP (B.genericShimuraVariety ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass coverModel.structureMorphism)
    (coverHealthy : (B.genericShimuraVariety ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass.IsHealthyRegular coverAllLevel.structureMorphism)
    (coverIntegral : AlgebraicGeometry.IsIntegralHom coverAllLevel.proj) :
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
  baseGenericIso := baseIso
  baseModel_isSmoothIntegralModel := baseGeometry
  baseModel_allLevelEP := ⟨baseAllLevel⟩
  baseTower := baseTower
  coverModel := coverModel
  coverGenericToBaseModel := coverGenericToBaseModel
  coverNormalization := coverNormalization
  coverNormalization_over := coverNormalization_over
  coverNormalization_isNormalization := coverNormalization_isNormalization
  coverModel_proEtale := coverModel_proEtale
  coverGenericIso := coverIso
  coverModel_isSmoothIntegralModel := coverGeometry
  coverAllLevel := coverAllLevel
  coverAllLevel_healthy := coverHealthy
  coverAllLevel_integral := coverIntegral

end VasiuICM.ModularCurveLiteralSemantics
#print axioms VasiuICM.ModularCurveLiteralSemantics.correctedPreabelianFiniteTransferData
