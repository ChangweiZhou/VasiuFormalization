import RequestProject.Vasiu.ModularCurveLiteralSemantics

/-!
# The modular Hodge-cover model as an actual relative normalization

Va3 6.1.2 and GST §8.2.3 do not *select* the Hodge-cover integral model: they
*construct* it, as

> the normalization of `𝓜_{O_(v₁)}` in the ring of fractions `𝓡` of
> `Sh_{H₁}(G₁,X₁)`.

Until now the modular production caller had to supply five separate objects
for that one construction: the cover model, the generic-to-model morphism in
which the normalization is taken, the normalization morphism, its factorization
over `Spec O_(v)`, and the proof that it *is* a normalization.  This module
removes all five from the caller by carrying out the source construction:

* `ModularCurveLiteralSemantics.coverToAdjointFiniteMap` — the actual Va3 §2.4
  finite map of Shimura quadruples `(G₁,X₁,H₁,v) → (G^ad,X^ad,H^ad,v)` for the
  modular data, whose derived-group map is the standard `SL₂ → PGL₂` isogeny;
* `ModularCurveLiteralSemantics.coverGenericFunctoriality` — Deligne
  functoriality applied to that finite map, i.e. the actual generic Shimura
  morphism `Sh_{H₁}(G₁,X₁) → Sh_{H^ad}(G^ad,X^ad)`;
* `ModularCurveLiteralSemantics.coverGenericToBaseModel` — the actual
  generic-to-model morphism obtained by composing that morphism with the
  generic-fibre identification carried by the base integral canonical model;
* `ModularCurveLiteralSemantics.coverNormalizationModel`,
  `coverNormalizationMorphism` — Mathlib's actual relative normalization
  (Stacks 035H) of the base model in that generic object, together with the
  proof `coverNormalizationMorphism_isNormalization` that it is one;
* `ModularCurveLiteralSemantics.correctedPreabelianTransferDataOfBase` — the
  modular transfer carrier with all five cover objects constructed internally.

What is *not* removed, and is not claimed here: the existence of the base
integral canonical model, its finite-level tower, pro-étaleness of the
constructed normalization, and the integral-canonical-model property of the
cover.  Those remain explicit inputs.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. The finite map of Shimura quadruples `G₁ → G^ad` -/

/-- **The actual Va3 §2.4 finite map of Shimura triples
`(G₁,X₁,H₁) → (G^ad,X^ad,H^ad)` for the modular data.**

The group map is the represented adjoint quotient `GL₂ → PGL₂`, the derived
groups are the represented `SL₂ ⊆ GL₂` and the whole represented `PGL₂`, and
the induced derived map is the standard `SL₂ → PGL₂` map, which is a central
isogeny by the retained SGA 3 theorem.  Finite-adelic level compatibility is
the already proved modular level containment. -/
def coverToAdjointFiniteTripleMap (five_le_p : 5 ≤ p)
    (standardDerivedCentralIsogeny :
      ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny) :
    FiniteShimuraTripleMap boundary
      ModularCurveShimura.rationalGroup ModularCurveShimura.adjointGroup
      (.cover) (.adjoint)
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p)) where
  sourceIsShimuraPair := cover_isShimuraPair
  targetIsShimuraPair := adjoint_isShimuraPair
  pairMap :=
    { hom := GL2Adjoint.adjointQuotient
      mapsDatum := quotient_mapsDatum }
  sourceDerived := ModularCurveDerived.specialLinear
  targetDerived :=
    AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup
  derivedMap := ModularCurveToricTarget.standardCoverDerivedToAdjoint
  derivedMap_commutes := by
    exact ((AffineGroupHopf.ClosedSubgroup.whole
      ModularCurveShimura.adjointGroup).inclusion_comp_factorMap
        (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
          ModularCurveDerived.specialLinear.inclusion) _).symm
  derivedMap_isCentralIsogeny := by
    have h := ModularCurveToricTarget.targetCoverDerivedToAdjoint_isCentralIsogeny
      standardDerivedCentralIsogeny
    rwa [ModularCurveToricTarget.targetCoverDerivedToAdjoint_eq_standard] at h
  levelCompatibility :=
    standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- **The same map as an actual finite map of Shimura quadruples at the fixed
modular reflex prime.**

All modular reflex fields are the one computed field `ℚ`, so the reflex-field
inclusion is the identity and the cover prime is the base prime lying over
itself. -/
def coverToAdjointFiniteMap (five_le_p : 5 ≤ p)
    (standardDerivedCentralIsogeny :
      ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny) :
    FiniteShimuraQuadrupleMap boundary
      ModularCurveShimura.rationalGroup ModularCurveShimura.adjointGroup
      (.cover) (.adjoint)
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (basePrime p hp) (basePrime p hp) where
  tripleMap := coverToAdjointFiniteTripleMap five_le_p standardDerivedCentralIsogeny
  targetReflexField_le_source := le_rfl
  sourcePrime_liesOver_target := (basePrime p hp).liesOver_refl

/-! ## 2. Deligne functoriality at the modular index -/

variable (B : ModelGeometryBoundary boundary)

/-- **The actual generic Shimura morphism `Sh_{H₁}(G₁,X₁) → Sh_{H^ad}(G^ad,X^ad)`
of the modular data**, obtained from the boundary's Deligne functoriality
theorem applied to the constructed finite quadruple map.  No caller supplies
it. -/
def coverGenericFunctoriality (five_le_p : 5 ≤ p)
    (standardDerivedCentralIsogeny :
      ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny) :
    GenericShimuraBaseChangeMap
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp))
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp))
      (coverToAdjointFiniteMap five_le_p standardDerivedCentralIsogeny).genericBaseMap :=
  B.finiteMapFunctoriality
    (coverToAdjointFiniteMap five_le_p standardDerivedCentralIsogeny)

/-! ## 3. The generic-to-model morphism in which the normalization is taken -/

variable (five_le_p : 5 ≤ p)
variable (standardDerivedCentralIsogeny :
  ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny)
variable (baseModel : IntegralModelScheme (basePrime p hp).localRing)
variable (baseModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.adjointGroup
  (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p))
  (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)

/-- The generic-fibre identification carried by the base integral canonical
model: `𝓜_K ≅ Sh_{H^ad}(G^ad,X^ad)`.  It is part of the ICM property, not an
extra input. -/
def baseGenericIso :
    ICMGeometry.genericFibre baseModel.structureMorphism ≅
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier :=
  baseModel_isICM.choose

/-- **The actual morphism `Sh_{H₁}(G₁,X₁) → 𝓜` in which Va3 6.1.2 takes the
normalization.**

It is the composite of the constructed generic Shimura morphism
`Sh_{H₁}(G₁,X₁) → Sh_{H^ad}(G^ad,X^ad)_{O_(v)}`, the projection of the
functoriality pullback, the inverse of the generic-fibre identification of the
base integral canonical model, and the generic-fibre projection
`𝓜_K → 𝓜`.  Quasi-compactness and quasi-separatedness come from integrality
of the Shimura morphism and affineness of the two arithmetic base changes. -/
def coverToBaseModelHom :
    (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier ⟶
      baseModel.carrier :=
    (coverGenericFunctoriality B five_le_p standardDerivedCentralIsogeny).hom ≫
      pullback.fst
        (B.genericShimuraVariety ModularCurveShimura.adjointGroup
          (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.adjoint) (boundary.reflexField (.adjoint))
          (basePrime p hp)).structureMorphism
        (coverToAdjointFiniteMap five_le_p standardDerivedCentralIsogeny).genericBaseMap ≫
      (baseGenericIso B five_le_p baseModel baseModel_isICM).inv ≫
      ICMGeometry.genericFibreProj baseModel.structureMorphism

/-- The arithmetic base map of the constructed finite quadruple map is affine:
it is the spectrum of an actual ring homomorphism. -/
instance coverToAdjointFiniteMap_genericBaseMap_isAffineHom :
    IsAffineHom
      (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p
        standardDerivedCentralIsogeny).genericBaseMap := by
  change IsAffineHom (Spec.map _)
  infer_instance

/-- The generic-to-model morphism is quasi-compact: the Shimura morphism is
integral, both arithmetic base changes are affine, and the remaining factor is
an isomorphism. -/
theorem coverToBaseModelHom_quasiCompact :
    QuasiCompact (coverToBaseModelHom B five_le_p standardDerivedCentralIsogeny
      baseModel baseModel_isICM) := by
  letI : QuasiCompact (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiCompact _
  letI : QuasiCompact (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiCompact (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  unfold coverToBaseModelHom
  infer_instance

/-- The generic-to-model morphism is quasi-separated, by the same three
factors. -/
theorem coverToBaseModelHom_quasiSeparated :
    QuasiSeparated (coverToBaseModelHom B five_le_p standardDerivedCentralIsogeny
      baseModel baseModel_isICM) := by
  letI : QuasiSeparated (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiSeparated _
  letI : QuasiSeparated (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiSeparated (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  unfold coverToBaseModelHom
  infer_instance

/-- The bundled generic-to-model morphism, with the quasi-compactness and
quasi-separatedness required by relative normalization. -/
def coverGenericToBaseModel :
    GenericToModelMap
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
      baseModel.carrier where
  hom := coverToBaseModelHom B five_le_p standardDerivedCentralIsogeny baseModel
    baseModel_isICM
  quasiCompact := coverToBaseModelHom_quasiCompact B five_le_p
    standardDerivedCentralIsogeny baseModel baseModel_isICM
  quasiSeparated := coverToBaseModelHom_quasiSeparated B five_le_p
    standardDerivedCentralIsogeny baseModel baseModel_isICM

/-! ## 4. The cover model as the actual relative normalization -/

/-- **The actual normalization morphism `ν : 𝓜₁ → 𝓜`** of Va3 6.1.2, namely
Mathlib's relative normalization (Stacks 035H) of the base model in the
constructed generic object. -/
def coverNormalizationMorphism :
    (coverGenericToBaseModel B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM).hom.normalization ⟶ baseModel.carrier :=
  (coverGenericToBaseModel B five_le_p standardDerivedCentralIsogeny baseModel
    baseModel_isICM).hom.fromNormalization

/-- **The actual cover integral model `𝓜₁`**: the normalization scheme, with
its structure morphism over `Spec O_(v)` given by composing `ν` with the base
model's structure morphism. -/
def coverNormalizationModel : IntegralModelScheme (basePrime p hp).localRing where
  carrier := (coverGenericToBaseModel B five_le_p standardDerivedCentralIsogeny
    baseModel baseModel_isICM).hom.normalization
  structureMorphism :=
    coverNormalizationMorphism B five_le_p standardDerivedCentralIsogeny baseModel
      baseModel_isICM ≫ baseModel.structureMorphism

@[simp] theorem coverNormalizationModel_structureMorphism :
    (coverNormalizationModel B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM).structureMorphism =
      coverNormalizationMorphism B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM ≫ baseModel.structureMorphism := rfl

/-- The constructed morphism `𝓜₁ → 𝓜` really is the normalization of `𝓜` in
the constructed generic object. -/
theorem coverNormalizationMorphism_isNormalization :
    SchemeNormalization.IsNormalizationOfIn
      (coverGenericToBaseModel B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM).hom
      (coverNormalizationMorphism B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM) :=
  SchemeNormalization.isNormalizationOfIn_self _

/-! ## 5. The transfer carrier with the cover objects constructed -/

/-- **The modular preabelian transfer carrier, with the whole Va3 6.1.2 cover
normalization constructed internally.**

Compared with `correctedPreabelianTransferData` this constructor no longer
takes `coverModel`, `coverGenericToBaseModel`, `coverNormalization`,
`coverNormalization_over` or `coverNormalization_isNormalization`: all five are
the single relative normalization built above.  The remaining model inputs are
the base integral canonical model with its tower and the two deep clauses of
Va3 6.1.2 about the constructed normalization — that it is pro-étale and that
it is an integral canonical model. -/
def correctedPreabelianTransferDataOfBase
    (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
    (coverModel_proEtale :
      ProEtale.IsVasiuProEtaleCover
        (coverNormalizationMorphism B five_le_p standardDerivedCentralIsogeny
          baseModel baseModel_isICM))
    (coverModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel B five_le_p standardDerivedCentralIsogeny baseModel
        baseModel_isICM)) :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary B :=
  correctedPreabelianTransferData B five_le_p standardDerivedCentralIsogeny
    baseModel baseModel_isICM baseTower
    (coverNormalizationModel B five_le_p standardDerivedCentralIsogeny baseModel
      baseModel_isICM)
    (coverGenericToBaseModel B five_le_p standardDerivedCentralIsogeny baseModel
      baseModel_isICM)
    (coverNormalizationMorphism B five_le_p standardDerivedCentralIsogeny baseModel
      baseModel_isICM)
    rfl
    (coverNormalizationMorphism_isNormalization B five_le_p
      standardDerivedCentralIsogeny baseModel baseModel_isICM)
    coverModel_proEtale coverModel_isICM

end ModularCurveLiteralSemantics
end VasiuICM
