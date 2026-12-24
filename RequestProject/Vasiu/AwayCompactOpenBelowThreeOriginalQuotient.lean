import RequestProject.Vasiu.AwayPrincipalThreeSubgroupQuotientChoiceIso
import RequestProject.Vasiu.OriginalArithmeticDrinfeldPrincipalCofinality

/-! Produced quotients of the SAME original limit for actual compact-open
subgroups contained in K(3). The finite level is selected by proved original
arithmetic cofinality, and independence is the produced canonical quotient iso.
This does not assert an action or quotient for compact opens outside K(3). -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance compactOpenOriginalQuotientTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (U : FiniteLevel.CompactOpenSubgroup
  (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))

def awayCompactOpenOriginalQuotientIndex :
    ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing) :=
  ⟨Classical.choose (originalArithmeticDrinfeld_principal_cofinal p hp hp5 U),
    (Classical.choose_spec (originalArithmeticDrinfeld_principal_cofinal p hp hp5 U)).1⟩

theorem awayCompactOpenOriginalQuotientIndex_le :
    generalLinearTwoAwayFromPPrincipalLevel p hp
      (awayCompactOpenOriginalQuotientIndex p hp hp5 U).val.val ≤ U.toSubgroup :=
  (Classical.choose_spec (originalArithmeticDrinfeld_principal_cofinal p hp hp5 U)).2.2.1

variable (hU : U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)

abbrev awayCompactOpenOriginalQuotientScheme : Scheme :=
  awaySubgroupOriginalQuotientScheme p hp hp5 U.toSubgroup hU
    (awayCompactOpenOriginalQuotientIndex p hp hp5 U)

def awayCompactOpenOriginalLimitQuotientMap :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      awayCompactOpenOriginalQuotientScheme p hp hp5 U hU :=
  awaySubgroupOriginalLimitQuotientMap p hp hp5 U.toSubgroup hU
    (awayCompactOpenOriginalQuotientIndex p hp hp5 U)

theorem awayCompactOpenOriginalLimitQuotientMap_invariant (u : U.toSubgroup) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫
      awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU =
        awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU :=
  awaySubgroupOriginalLimitQuotientMap_invariant p hp hp5 U.toSubgroup hU _ u

theorem awayCompactOpenOriginalLimit_quotient_descent {Z : Scheme}
    (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶ Z)
    (hf : ∀ u : U.toSubgroup,
      (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫ f = f) :
    ∃! k : awayCompactOpenOriginalQuotientScheme p hp hp5 U hU ⟶ Z,
      awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU ≫ k = f :=
  awaySubgroupOriginalLimit_quotient_descent p hp hp5 U.toSubgroup hU _
    (awayCompactOpenOriginalQuotientIndex_le p hp hp5 U) f hf

def awayCompactOpenOriginalQuotientToLevelIso
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hi : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val ≤ U.toSubgroup) :
    awayCompactOpenOriginalQuotientScheme p hp hp5 U hU ≅
      awaySubgroupOriginalQuotientScheme p hp hp5 U.toSubgroup hU i :=
  awaySubgroupOriginalQuotientChoiceIso p hp hp5 U.toSubgroup hU _ i
    (awayCompactOpenOriginalQuotientIndex_le p hp hp5 U) hi

@[reassoc] theorem awayCompactOpenOriginalQuotientToLevelIso_readback
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hi : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val ≤ U.toSubgroup) :
    awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU ≫
      (awayCompactOpenOriginalQuotientToLevelIso p hp hp5 U hU i hi).hom =
        awaySubgroupOriginalLimitQuotientMap p hp hp5 U.toSubgroup hU i :=
  awaySubgroupOriginalQuotientChoiceIso_readback p hp hp5 U.toSubgroup hU _ i
    (awayCompactOpenOriginalQuotientIndex_le p hp hp5 U) hi

end VasiuICM
#print axioms VasiuICM.awayCompactOpenOriginalQuotientIndex_le
#print axioms VasiuICM.awayCompactOpenOriginalLimit_quotient_descent
#print axioms VasiuICM.awayCompactOpenOriginalQuotientToLevelIso_readback
