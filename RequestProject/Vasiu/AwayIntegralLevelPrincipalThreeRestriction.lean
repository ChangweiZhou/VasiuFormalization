import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues
import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom

/-! Restriction of full ORIGINAL integral residues to the existing ORIGINAL
principal-three subgroup, retaining the actual represented point. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)

def awayPrincipalThreeToIntegralLevel :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) where
  toFun g := ⟨g.val, g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem awayPrincipalThreeToIntegralLevel_coe
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayPrincipalThreeToIntegralLevel p hp g).val = g.val := rfl

theorem awayPrincipalThreeToIntegralLevel_matrix
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayIntegralLevelMatrixHom p hp (awayPrincipalThreeToIntegralLevel p hp g) =
      awayPrincipalThreeIntegralMatrixHom p hp g := rfl

theorem awayIntegralLevelOriginalIndexResidue_principalThree
    (hp5 : 5 ≤ p) (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i (awayPrincipalThreeToIntegralLevel p hp g) =
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g).val := rfl

theorem awayIntegralLevelOriginalIndexResidue_principalThree_inverse
    (hp5 : 5 ≤ p) (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i
      (awayPrincipalThreeToIntegralLevel p hp g)⁻¹ =
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹).val := by
  rw [← map_inv (awayPrincipalThreeToIntegralLevel p hp)]
  exact awayIntegralLevelOriginalIndexResidue_principalThree p hp hp5 i g⁻¹

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeToIntegralLevel
#print axioms VasiuICM.awayIntegralLevelOriginalIndexResidue_principalThree_inverse
