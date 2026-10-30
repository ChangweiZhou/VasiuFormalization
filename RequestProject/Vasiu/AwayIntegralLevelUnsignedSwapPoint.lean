import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues
import RequestProject.Vasiu.AwayIntegralMatrixImage
import RequestProject.Vasiu.UnsignedSwapMatrixConjugation

/-! The actual unsigned J as a point of the ORIGINAL whole integral level.
It is deliberately not claimed to lie in the principal-three subgroup. -/
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate GeneralLinearTwoAwayFromPCompactness
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)

def awayIntegralLevelUnsignedSwap :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) := by
  let J := awayIntegralMatrixImage p hp (unsignedSwapMatrixUnit (RationalAwayFromPIntegralProduct p))
  refine ⟨(affineGroupPointsMulEquiv (Fin 2) ℚ).symm J.val, ?_⟩
  change generalLinearTwoAwayFromPMatrixIntegral
    ((affineGroupPointsMulEquiv (Fin 2) ℚ)
      ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm J.val))
  rw [MulEquiv.apply_symm_apply]
  exact J.property

theorem awayIntegralLevelUnsignedSwap_matrix :
    awayIntegralLevelMatrixHom p hp (awayIntegralLevelUnsignedSwap p hp) =
      awayIntegralMatrixImage p hp (unsignedSwapMatrixUnit (RationalAwayFromPIntegralProduct p)) := by
  apply Subtype.ext
  exact (affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply _

theorem awayIntegralLevelUnsignedSwap_original_matrix :
    (affineGroupPointsMulEquiv (Fin 2) ℚ) (awayIntegralLevelUnsignedSwap p hp).val =
      unsignedSwapMatrixUnit (RationalAwayFromPAdeleRing p hp) := by
  have hh := congrArg Subtype.val (awayIntegralLevelUnsignedSwap_matrix p hp)
  exact hh.trans (unsignedSwapMatrixUnit_map (integralRingHom (hell := hp)))

theorem awayIntegralLevelUnsignedSwap_inv :
    (awayIntegralLevelUnsignedSwap p hp)⁻¹ = awayIntegralLevelUnsignedSwap p hp := by
  apply awayIntegralLevelMatrixHom_injective p hp
  calc
    _ = (awayIntegralLevelMatrixHom p hp (awayIntegralLevelUnsignedSwap p hp))⁻¹ := map_inv _ _
    _ = (awayIntegralMatrixImage p hp
        (unsignedSwapMatrixUnit (RationalAwayFromPIntegralProduct p)))⁻¹ :=
      congrArg Inv.inv (awayIntegralLevelUnsignedSwap_matrix p hp)
    _ = awayIntegralMatrixImage p hp
        ((unsignedSwapMatrixUnit (RationalAwayFromPIntegralProduct p))⁻¹) := (map_inv _ _).symm
    _ = awayIntegralMatrixImage p hp
        (unsignedSwapMatrixUnit (RationalAwayFromPIntegralProduct p)) := by
      rw [unsignedSwapMatrixUnit_inv]
    _ = _ := (awayIntegralLevelUnsignedSwap_matrix p hp).symm

theorem awayIntegralLevelUnsignedSwap_indexResidue
    (hp5 : 5 ≤ p) (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i (awayIntegralLevelUnsignedSwap p hp) =
      unsignedSwapMatrixUnit (ZMod i.val.val) := by
  change awayIntegralMatrixResidue p hp i.val.val _ _
    (awayIntegralLevelMatrixHom p hp (awayIntegralLevelUnsignedSwap p hp)) = _
  rw [awayIntegralLevelUnsignedSwap_matrix, awayIntegralMatrixResidue_image,
    unsignedSwapMatrixUnit_map]

theorem awayIntegralLevelUnsignedSwap_inverseIndexResidue
    (hp5 : 5 ≤ p) (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i (awayIntegralLevelUnsignedSwap p hp)⁻¹ =
      unsignedSwapMatrixUnit (ZMod i.val.val) := by
  rw [awayIntegralLevelUnsignedSwap_inv, awayIntegralLevelUnsignedSwap_indexResidue]

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelUnsignedSwap
#print axioms VasiuICM.awayIntegralLevelUnsignedSwap_original_matrix
#print axioms VasiuICM.awayIntegralLevelUnsignedSwap_inverseIndexResidue
