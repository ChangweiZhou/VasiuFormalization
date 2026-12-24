import RequestProject.Vasiu.AwayOriginalRepresentedLimitAction
import RequestProject.Vasiu.AwayIntegralPositiveOuterWordNormalization

/-! Actual positive-degree generator readback. The group
parameter is the INVERSE diagonal, as required by the original contravariant
scheme convention. Inversion is performed over Q and then mapped to the away
adeles, never in the integral coefficient ring. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p)

 def awayOriginalPositiveDegreeNormalForm
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (hg : (g⁻¹).val = weightedDiagonalTwo d) :
    AwayOriginalRationalNormalFormData p hp g where
  a := 1
  b := 1
  d := d
  a_pos := by decide
  b_pos := by decide
  d_pos := hd
  a_coprime := Nat.coprime_one_left p
  b_coprime := Nat.coprime_one_left p
  d_coprime := hdp
  L := 1
  U := 1
  factorization := by
    simpa only [map_one, Subgroup.coe_one, Units.val_one, one_mul, mul_one,
      Nat.cast_one, div_one, weightedDiagonalTwo] using hg

 theorem awayOriginalRationalLimitAction_positiveDegree
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (hg : (g⁻¹).val = weightedDiagonalTwo d) :
    awayOriginalRationalLimitAction p hp hp5 g =
      originalPositiveDegreeLimitAction ((basePrime p hp).localRing)
        (awayPrimePositiveDegree p hp d hd hdp) := by
  rw [awayOriginalRationalLimitAction_of_normalForm p hp hp5 g
    (awayOriginalPositiveDegreeNormalForm p hp d hd hdp g hg)]
  change awayIntegralLevelOriginalLimitAction p hp hp5 1 *
    originalPositiveDegreeLimitAction ((basePrime p hp).localRing)
      (awayPrimePositiveDegree p hp d hd hdp) *
    awayIntegralLevelOriginalLimitAction p hp hp5 1 = _
  simp only [map_one, one_mul, mul_one]

/-- A genuine rational GL matrix; positivity supplies the only nonzero premise. -/
 def positiveRationalDiagonalUnit (d : ℕ) (hd : 0 < d) :
    Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := weightedDiagonalTwo d
  inv := Matrix.diagonal ![1, (d : ℚ)⁻¹]
  val_inv := by
    have h : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    rw [weightedDiagonalTwo, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  inv_val := by
    have h : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    rw [weightedDiagonalTwo, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

 def awayOriginalPositiveDegreeMatrix :
    GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp) :=
  (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
    (positiveRationalDiagonalUnit d hd))⁻¹

 theorem awayOriginalPositiveDegreeMatrix_inverse :
    ((awayOriginalPositiveDegreeMatrix p hp d hd)⁻¹).val = weightedDiagonalTwo d := by
  simp only [awayOriginalPositiveDegreeMatrix, inv_inv]
  change (weightedDiagonalTwo d : Matrix (Fin 2) (Fin 2) ℚ).map
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)) = weightedDiagonalTwo d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedDiagonalTwo]

 def awayOriginalPositiveDegreePoint :
    GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (awayOriginalPositiveDegreeMatrix p hp d hd)

 theorem awayOriginalRepresentedLimitAction_positiveDegree :
    awayOriginalRepresentedLimitAction p hp hp5
      (awayOriginalPositiveDegreePoint p hp d hd) =
    originalPositiveDegreeLimitAction ((basePrime p hp).localRing)
      (awayPrimePositiveDegree p hp d hd hdp) := by
  rw [awayOriginalRepresentedLimitAction_apply]
  simp only [awayOriginalPositiveDegreePoint, MulEquiv.apply_symm_apply]
  exact awayOriginalRationalLimitAction_positiveDegree p hp hp5 d hd hdp _
    (awayOriginalPositiveDegreeMatrix_inverse p hp d hd)

 theorem awayOriginalRepresentedLimitAction_positiveDegree_hom :
    (awayOriginalRepresentedLimitAction p hp hp5
      (awayOriginalPositiveDegreePoint p hp d hd)).asIso.hom.left =
    originalPositiveDegreeLimitMap ((basePrime p hp).localRing)
      (awayPrimePositiveDegree p hp d hd hdp) := by
  rw [awayOriginalRepresentedLimitAction_positiveDegree,
    originalPositiveDegreeLimitAction_hom]

end VasiuICM
#print axioms VasiuICM.awayOriginalRationalLimitAction_positiveDegree
#print axioms VasiuICM.awayOriginalPositiveDegreeMatrix_inverse
#print axioms VasiuICM.awayOriginalRepresentedLimitAction_positiveDegree_hom
