import RequestProject.Vasiu.AwayOriginalRationalNormalFormData
import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation

/-! The rational scalar matrix represented by each chosen
inverse normal form, derived by cancellation of its genuine outer GL units.
The degree diagonal is not assumed invertible for the cancellation lemma. -/
noncomputable section
namespace VasiuICM

 theorem matrix_outerUnits_scalar_cancel
    {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix.GeneralLinearGroup ι S) (X D : Matrix ι ι S) (r : S)
    (h : P.val*X*Q.val = r • D) :
    r • ((P⁻¹).val*D*(Q⁻¹).val) = X := by
  calc
    _ = (P⁻¹).val*(r • D)*(Q⁻¹).val := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (P⁻¹).val*(P.val*X*Q.val)*(Q⁻¹).val := by rw [h]
    _ = X := by
      simp only [← Matrix.mul_assoc, Units.inv_mul, one_mul]
      rw [Matrix.mul_assoc, Units.mul_inv, mul_one]

 theorem diagonal_rationalScalar_weightedDiagonalTwo
    {S : Type} [CommRing S] (r : S) (d : ℕ) :
    (Matrix.diagonal ![r,(d:S)*r] : Matrix (Fin 2) (Fin 2) S) =
      r • weightedDiagonalTwo d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedDiagonalTwo, Matrix.smul_apply, smul_eq_mul, mul_comm]

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
variable (t : AwayOriginalRationalNormalFormData p hp g)

theorem awayOriginalRationalNormalForm_inverseMatrix :
    algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((t.a:ℚ)/(t.b:ℚ)) •
      ((awayIntegralLevelMatrixHom p hp t.L⁻¹).val.val * weightedDiagonalTwo t.d *
        (awayIntegralLevelMatrixHom p hp t.U⁻¹).val.val) = (g⁻¹).val := by
  have hfac : (awayIntegralLevelMatrixHom p hp t.L).val.val * (g⁻¹).val *
      (awayIntegralLevelMatrixHom p hp t.U).val.val =
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((t.a:ℚ)/(t.b:ℚ)) •
        weightedDiagonalTwo t.d :=
    t.factorization.trans (diagonal_rationalScalar_weightedDiagonalTwo _ t.d)
  have hh := matrix_outerUnits_scalar_cancel
    (awayIntegralLevelMatrixHom p hp t.L).val
    (awayIntegralLevelMatrixHom p hp t.U).val
    (g⁻¹).val (weightedDiagonalTwo t.d)
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((t.a:ℚ)/(t.b:ℚ))) hfac
  simpa only [map_inv, Subgroup.coe_inv] using! hh

end VasiuICM
#print axioms VasiuICM.matrix_outerUnits_scalar_cancel
#print axioms VasiuICM.diagonal_rationalScalar_weightedDiagonalTwo
#print axioms VasiuICM.awayOriginalRationalNormalForm_inverseMatrix
