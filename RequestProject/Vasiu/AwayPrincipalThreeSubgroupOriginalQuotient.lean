import RequestProject.Vasiu.AwayPrincipalThreeSubgroupResidualImages
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupQuotientDescent
import RequestProject.Vasiu.AwayPrincipalThreeOriginalLimitActionReadback

/-! The literal finite invariant quotient attached to an actual subgroup U≤K3
at an original arithmetic level. Its limit map is U-invariant. Categorical
quotient and choice independence require, and separately prove, K(i)≤U. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)
  (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

abbrev awaySubgroupOriginalQuotientScheme : Scheme :=
  Spec (CommRingCat.of (originalKernelSubgroupInvariantAlgebra ((basePrime p hp).localRing)
    i.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
      (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (awaySubgroupOriginalResidualImage p hp hp5 U hU i)))

def awaySubgroupOriginalStageQuotientMap :
    Spec (CommRingCat.of
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶
        awaySubgroupOriginalQuotientScheme p hp hp5 U hU i :=
  originalKernelSubgroupQuotientProj ((basePrime p hp).localRing) i.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
      (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (awaySubgroupOriginalResidualImage p hp hp5 U hU i)

def awaySubgroupOriginalLimitQuotientMap :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      awaySubgroupOriginalQuotientScheme p hp hp5 U hU i :=
  originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫
    awaySubgroupOriginalStageQuotientMap p hp hp5 U hU i

theorem awaySubgroupOriginalLimitQuotientMap_invariant (u : U) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫
      awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i =
        awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i := by
  have hm : awayPrincipalThreeOriginalIndexResidue p hp hp5 i (Subgroup.inclusion hU u)⁻¹ ∈
      awaySubgroupOriginalResidualImage p hp hp5 U hU i := by
    refine ⟨u⁻¹,?_⟩
    change awayPrincipalThreeOriginalIndexResidue p hp hp5 i (Subgroup.inclusion hU (u⁻¹)) = _
    rw [map_inv]
  unfold awaySubgroupOriginalLimitQuotientMap
  rw [← Category.assoc, awayPrincipalThreeOriginalLimitAction_projection, Category.assoc]
  exact congrArg (fun f => originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫ f)
    (originalKernelSubgroupQuotientProj_invariant ((basePrime p hp).localRing)
      i.property (dvd_refl 3)
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
        (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (dvd_refl 3))
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
      (awaySubgroupOriginalResidualImage p hp hp5 U hU i) ⟨_,hm⟩)

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginalLimitQuotientMap
#print axioms VasiuICM.awaySubgroupOriginalLimitQuotientMap_invariant
