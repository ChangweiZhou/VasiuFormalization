import RequestProject.Vasiu.OriginalPositiveDegreeTwoStageEncoding
import RequestProject.Vasiu.AwayIntegralLevelOriginalUnsignedSwapLimit

/-! Encode a single positive-degree original word as two
positive degrees, retaining arbitrary outer integral factors in their order.
No diagonal is commuted across either outer factor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
variable (f a : originalInvertiblePositiveDegrees ((basePrime p hp).localRing))
variable (L U : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "S" => awayIntegralLevelUnsignedSwap p hp

theorem awayIntegralSinglePositiveWord_encoding :
    (awayIntegralLevelOriginalLimitMap p hp hp5 L ≫
      originalPositiveDegreeLimitMap R f ≫ awayIntegralLevelOriginalLimitMap p hp hp5 U) =
    (awayIntegralLevelOriginalLimitMap p hp hp5 L ≫
      originalPositiveDegreeLimitMap R (f*a) ≫ awayIntegralLevelOriginalLimitMap p hp hp5 S ≫
      originalPositiveDegreeLimitMap R a ≫ awayIntegralLevelOriginalLimitMap p hp hp5 (U*S)) := by
  rw [awayIntegralLevelOriginalLimitMap_mul]
  simp only [awayIntegralLevelOriginalLimitMap_unsignedSwap]
  have he := originalPositiveDegreeLimitMap_twoStageEncoding R f a
  have hh := congrArg (fun z => awayIntegralLevelOriginalLimitMap p hp hp5 L ≫ z ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 U) he
  simpa only [Category.assoc] using! hh.symm

theorem awayIntegralSinglePositiveWord_firstDegree_two_le (ha : 2≤a.val) :
    2≤(f*a).val := by
  change 2≤f.val*a.val
  have hf := f.property.1
  nlinarith

theorem awayIntegralSinglePositiveWord_degreeProduct :
    (f*a).val*a.val = a.val*a.val*f.val := by
  change f.val*a.val*a.val = a.val*a.val*f.val
  ring

/-- A purely ordered matrix calculation, valid over any commutative ring. -/
theorem outerWeightedDiagonalTwo_twoStageEncoding
    {K : Type} [CommRing K] (f a : ℕ) (P Q : Matrix (Fin 2) (Fin 2) K) :
    P * weightedDiagonalTwo (f*a) * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) K) *
      weightedDiagonalTwo a * ((!![0,1;1,0] : Matrix (Fin 2) (Fin 2) K)*Q) =
      (a:K) • (P*weightedDiagonalTwo f*Q) := by
  calc
    _ = P * (weightedDiagonalTwo (f*a) * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) K) *
        weightedDiagonalTwo a * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) K)) * Q := by
      simp only [Matrix.mul_assoc]
    _ = P * ((a:K) • weightedDiagonalTwo f) * Q := by
      rw [weightedDiagonalTwo_twoStageEncoding]
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Literal inverse-residue matrix of the represented swap. -/
theorem awayIntegralSinglePositiveWord_swapInverse_matrix :
    (awayIntegralLevelMatrixHom p hp (awayIntegralLevelUnsignedSwap p hp)⁻¹).val.val =
      (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) := by
  rw [awayIntegralLevelUnsignedSwap_inv]
  change ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ)
    (awayIntegralLevelUnsignedSwap p hp).val).val = _
  rw [awayIntegralLevelUnsignedSwap_original_matrix]
  rfl

theorem awayIntegralSinglePositiveWord_inverse_matrix :
    (awayIntegralLevelMatrixHom p hp L⁻¹).val.val * weightedDiagonalTwo (f.val*a.val) *
      (awayIntegralLevelMatrixHom p hp (awayIntegralLevelUnsignedSwap p hp)⁻¹).val.val *
      weightedDiagonalTwo a.val *
      (awayIntegralLevelMatrixHom p hp (U*awayIntegralLevelUnsignedSwap p hp)⁻¹).val.val =
    (a.val:RationalAwayFromPAdeleRing p hp) •
      ((awayIntegralLevelMatrixHom p hp L⁻¹).val.val * weightedDiagonalTwo f.val *
        (awayIntegralLevelMatrixHom p hp U⁻¹).val.val) := by
  rw [mul_inv_rev, map_mul]
  simp only [Subgroup.coe_mul, Units.val_mul,
    awayIntegralSinglePositiveWord_swapInverse_matrix]
  exact outerWeightedDiagonalTwo_twoStageEncoding f.val a.val _ _

end VasiuICM
#print axioms VasiuICM.awayIntegralSinglePositiveWord_encoding
#print axioms VasiuICM.awayIntegralSinglePositiveWord_firstDegree_two_le
#print axioms VasiuICM.awayIntegralSinglePositiveWord_degreeProduct
#print axioms VasiuICM.awayIntegralSinglePositiveWord_inverse_matrix
