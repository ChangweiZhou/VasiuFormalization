import RequestProject.Vasiu.ModularCurveLiteralBoundary

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace VasiuICM.ModularFiniteModelGeometry
open ModularCurveLiteralSemantics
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
    :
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
    :
    FiniteShimuraQuadrupleMap boundary
      ModularCurveShimura.rationalGroup ModularCurveShimura.adjointGroup
      (.cover) (.adjoint)
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (basePrime p hp) (basePrime p hp) where
  tripleMap := coverToAdjointFiniteTripleMap five_le_p
  targetReflexField_le_source := le_rfl
  sourcePrime_liesOver_target := (basePrime p hp).liesOver_refl

/-! ## 2. Deligne functoriality at the modular index -/

variable (B : ModelGeometryBoundary boundary)

/-- **The actual generic Shimura morphism `Sh_{H₁}(G₁,X₁) → Sh_{H^ad}(G^ad,X^ad)`
of the modular data**, obtained from the boundary's Deligne functoriality
theorem applied to the constructed finite quadruple map.  No caller supplies
it. -/
def coverGenericFunctoriality (five_le_p : 5 ≤ p)
    :
    GenericShimuraBaseChangeMap
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp))
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp))
      (coverToAdjointFiniteMap five_le_p).genericBaseMap :=
  B.finiteMapFunctoriality
    (coverToAdjointFiniteMap five_le_p)


#print axioms coverGenericFunctoriality
end VasiuICM.ModularFiniteModelGeometry
