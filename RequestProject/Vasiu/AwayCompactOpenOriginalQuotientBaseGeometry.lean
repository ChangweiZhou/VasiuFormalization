import RequestProject.Vasiu.AwayCompactOpenBelowThreeOriginalQuotient
import RequestProject.Vasiu.AwayPrincipalThreeSubgroupQuotientBase

/-! Geometry over the literal coefficient base for the produced compact-open
quotient, only for U contained in K(3). No arithmetic-base smoothness is inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance compactOpenQuotientBaseGeometryTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (U : FiniteLevel.CompactOpenSubgroup
  (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)

def awayCompactOpenOriginalQuotientBase :
    awayCompactOpenOriginalQuotientScheme p hp hp5 U hU ⟶
      Spec (CommRingCat.of (CoordinateRing ((basePrime p hp).localRing))) :=
  awaySubgroupOriginalQuotientBase p hp hp5 U.toSubgroup hU
    (awayCompactOpenOriginalQuotientIndex p hp hp5 U)

theorem awayCompactOpenOriginalQuotientBase_finiteEtale_surjective :
    IsFinite (awayCompactOpenOriginalQuotientBase p hp hp5 U hU) ∧
      Etale (awayCompactOpenOriginalQuotientBase p hp hp5 U hU) ∧
      Surjective (awayCompactOpenOriginalQuotientBase p hp hp5 U hU) :=
  awaySubgroupOriginalQuotientBase_finiteEtale_surjective p hp hp5 U.toSubgroup hU _

@[reassoc] theorem awayCompactOpenOriginalLimitQuotientMap_base :
    awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU ≫
      awayCompactOpenOriginalQuotientBase p hp hp5 U hU =
        originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) :=
  awaySubgroupOriginalLimitQuotientMap_base p hp hp5 U.toSubgroup hU _

end VasiuICM
#print axioms VasiuICM.awayCompactOpenOriginalQuotientBase_finiteEtale_surjective
#print axioms VasiuICM.awayCompactOpenOriginalLimitQuotientMap_base
