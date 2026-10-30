import RequestProject.Vasiu.AwayPrincipalThreeSubgroupOriginalQuotient
import RequestProject.Vasiu.OriginalPrescribedSubgroupQuotientBaseGeometry

/-! Literal coefficient-base map and geometry for the actual below-K(3)
finite invariant quotient. The SAME limit map lies over its existing base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)
  (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

def awaySubgroupOriginalQuotientBase :
    awaySubgroupOriginalQuotientScheme p hp hp5 U hU i ⟶
      Spec (CommRingCat.of (CoordinateRing ((basePrime p hp).localRing))) :=
  originalKernelSubgroupQuotientBase ((basePrime p hp).localRing)
    (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    (j := i.val) i.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
      (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (awaySubgroupOriginalResidualImage p hp hp5 U hU i)

theorem awaySubgroupOriginalQuotientBase_finiteEtale_surjective :
    IsFinite (awaySubgroupOriginalQuotientBase p hp hp5 U hU i) ∧
      Etale (awaySubgroupOriginalQuotientBase p hp hp5 U hU i) ∧
      Surjective (awaySubgroupOriginalQuotientBase p hp hp5 U hU i) :=
  originalKernelSubgroupQuotientBase_finiteEtale_surjective ((basePrime p hp).localRing)
    (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    (j := i.val) i.property (dvd_refl 3) _ _ _

@[reassoc] theorem awaySubgroupOriginalStageQuotientMap_base :
    awaySubgroupOriginalStageQuotientMap p hp hp5 U hU i ≫
      awaySubgroupOriginalQuotientBase p hp hp5 U hU i =
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).baseMap :=
  originalKernelSubgroupQuotientProj_base ((basePrime p hp).localRing)
    (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    (j := i.val) i.property (dvd_refl 3) _ _ _

@[reassoc] theorem awaySubgroupOriginalLimitQuotientMap_base :
    awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i ≫
      awaySubgroupOriginalQuotientBase p hp hp5 U hU i =
        originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) := by
  unfold awaySubgroupOriginalLimitQuotientMap
  rw [Category.assoc,awaySubgroupOriginalStageQuotientMap_base,
    originalPrescribedDrinfeldLimitProjection_over]

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginalQuotientBase_finiteEtale_surjective
#print axioms VasiuICM.awaySubgroupOriginalLimitQuotientMap_base
