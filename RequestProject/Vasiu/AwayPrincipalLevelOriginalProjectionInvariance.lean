import RequestProject.Vasiu.AwayPrincipalThreeOriginalLimitActionReadback
import RequestProject.Vasiu.AwayPrincipalLevelDivisibility

/-! The ORIGINAL subgroup K(i), for every original prescribed arithmetic
index i, preserves the actual i-th limit projection. This is deduced from
literal principal congruence and the checked inverse-residue action readback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def awayPrincipalLevelToThree (N : ℕ) (hthree : 3 ∣ N) :
    generalLinearTwoAwayFromPPrincipalLevel p hp N →*
      generalLinearTwoAwayFromPPrincipalLevel p hp 3 :=
  Subgroup.inclusion (generalLinearTwoAwayFromPPrincipalLevel_antitone p hp hthree)

theorem awayPrincipalLevel_inverse_indexResidue_eq_one
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    awayPrincipalThreeOriginalIndexResidue p hp hp5 i
      (awayPrincipalLevelToThree p hp i.val.val i.property g)⁻¹ = 1 := by
  apply Subtype.ext
  change awayIntegralMatrixResidue p hp i.val.val _ _
    (awayPrincipalThreeIntegralMatrixHom p hp
      (awayPrincipalLevelToThree p hp i.val.val i.property g)⁻¹) = 1
  apply (awayIntegralMatrixResidue_eq_one_iff p hp i.val.val
    (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) _).mpr
  exact (g⁻¹).property.2

@[reassoc] theorem awayPrincipalLevelOriginalLimitAction_projection
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5
      (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left ≫
        originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i := by
  rw [awayPrincipalThreeOriginalLimitAction_projection,
    awayPrincipalLevel_inverse_indexResidue_eq_one,originalReductionKernelMap_one,Category.comp_id]

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelToThree
#print axioms VasiuICM.awayPrincipalLevel_inverse_indexResidue_eq_one
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitAction_projection
