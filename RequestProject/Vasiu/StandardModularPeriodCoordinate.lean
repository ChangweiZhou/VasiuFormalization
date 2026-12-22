import RequestProject.Vasiu.StandardModularHodgePeriod

/-!
# The represented modular period coordinate

This file identifies the represented modular Hodge domain with the set of
non-real complex numbers.  The inverse is constructed by an explicit real
conjugating matrix, so this is a statement about the actual represented
`GL₂(ℝ)` conjugacy class rather than an abstract upper-half-plane boundary.
-/

namespace VasiuICM
namespace StandardModularPeriodCoordinate

open ModularCurveShimura
open StandardModularHodgePeriod

abbrev HodgeMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The complex numbers on which the represented period coordinate lives. -/
abbrev NonRealComplex := {τ : ℂ // τ.im ≠ 0}

/-- The complex structure whose period coordinate is `τ`. -/
noncomputable def coordinateMatrix (τ : ℂ) : HodgeMatrix :=
  !![ -(τ.re / τ.im), -((τ.re ^ 2 + τ.im ^ 2) / τ.im);
       (1 / τ.im), τ.re / τ.im ]

theorem coordinateMatrix_det_ne_zero (τ : ℂ) (hτ : τ.im ≠ 0) :
    (coordinateMatrix τ).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  change -(τ.re / τ.im) * (τ.re / τ.im) -
    (-((τ.re ^ 2 + τ.im ^ 2) / τ.im)) * (1 / τ.im) ≠ 0
  field_simp [hτ]
  rw [show -τ.re ^ 2 - -(τ.re ^ 2 + τ.im ^ 2) = τ.im ^ 2 by ring]
  exact div_ne_zero (pow_ne_zero 2 hτ) (pow_ne_zero 2 hτ)

noncomputable def coordinateGL (τ : ℂ) (hτ : τ.im ≠ 0) : RealGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (coordinateMatrix τ)
    (coordinateMatrix_det_ne_zero τ hτ)

/-- A real change of basis taking the standard complex structure to the one
with period coordinate `τ`. -/
noncomputable def conjugatingMatrix (τ : ℂ) : HodgeMatrix :=
  !![τ.im, -τ.re; 0, 1]

noncomputable def conjugatingGL (τ : ℂ) (hτ : τ.im ≠ 0) : RealGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (conjugatingMatrix τ) (by
    rw [Matrix.det_fin_two]
    simp [conjugatingMatrix, hτ])

theorem conjugation_eq_coordinate (τ : ℂ) (hτ : τ.im ≠ 0) :
    (conjugatingGL τ hτ : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) =
      (coordinateMatrix τ) * (conjugatingGL τ hτ : HodgeMatrix) := by
  rw [hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugatingGL, conjugatingMatrix, coordinateMatrix,
      complexUnitsToGL2, complexImaginaryUnit, complexMultiplicationMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hτ] <;>
    ring

theorem coordinateGL_eq_conjugation (τ : ℂ) (hτ : τ.im ≠ 0) :
    conjugatingGL τ hτ * hImaginaryMatrix * (conjugatingGL τ hτ)⁻¹ =
      coordinateGL τ hτ := by
  have hmul : (conjugatingGL τ hτ) * hImaginaryMatrix =
      coordinateGL τ hτ * (conjugatingGL τ hτ) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [hImaginaryMatrix_eq_complexMultiplication]
    fin_cases i <;> fin_cases j <;>
      simp [coordinateGL, conjugatingGL, conjugatingMatrix, coordinateMatrix,
        complexUnitsToGL2, complexImaginaryUnit, complexMultiplicationMatrix,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hτ] <;>
      ring
  calc
    conjugatingGL τ hτ * hImaginaryMatrix * (conjugatingGL τ hτ)⁻¹ =
        ((conjugatingGL τ hτ) * hImaginaryMatrix) *
          (conjugatingGL τ hτ)⁻¹ := by rw [mul_assoc]
    _ = (coordinateGL τ hτ * (conjugatingGL τ hτ)) *
          (conjugatingGL τ hτ)⁻¹ := by rw [hmul]
    _ = coordinateGL τ hτ := by simp

/-- The actual represented Hodge point having period coordinate `τ`. -/
noncomputable def hodgePointOfPeriod (τ : NonRealComplex) : HodgeDomain :=
  ⟨coordinateGL τ.1 τ.2, by
    refine ⟨conjugatingGL τ.1 τ.2, ?_⟩
    exact (coordinateGL_eq_conjugation τ.1 τ.2).symm⟩

theorem period_hodgePointOfPeriod (τ : NonRealComplex) :
    period (hodgePointOfPeriod τ) = τ.1 := by
  apply Complex.ext
  · simp [period, hodgePointOfPeriod, coordinateGL, coordinateMatrix]
    field_simp [τ.2]
  · simp [period, hodgePointOfPeriod, coordinateGL, coordinateMatrix]

theorem coordinateMatrix_period (J : HodgeDomain) :
    coordinateMatrix (period J) = (J.1 : HodgeMatrix) := by
  let a : ℝ := (J.1 : HodgeMatrix) 0 0
  let b : ℝ := (J.1 : HodgeMatrix) 0 1
  let c : ℝ := (J.1 : HodgeMatrix) 1 0
  let d : ℝ := (J.1 : HodgeMatrix) 1 1
  have hcoord := period_mul_lowerLeft_add_diag J
  have hre := congrArg Complex.re hcoord
  have him := congrArg Complex.im hcoord
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, Complex.add_im, Complex.mul_im,
    mul_zero, add_zero] at hre him
  norm_num at hre him
  have hsq00 := congrArg (fun M : HodgeMatrix => M 0 0)
    (hodgeMatrix_sq J)
  have hsq10 := congrArg (fun M : HodgeMatrix => M 1 0)
    (hodgeMatrix_sq J)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
    Matrix.one_apply, if_pos] at hsq00 hsq10
  norm_num at hsq00 hsq10
  change (period J).re * c + a = 0 at hre
  change (period J).im * c = 1 at him
  change a * a + b * c = -1 at hsq00
  change c * a + d * c = 0 at hsq10
  have hy : (period J).im ≠ 0 := period_im_ne_zero J
  have hcy : c * (period J).im = 1 := by
    simpa [mul_comm] using! him
  have hcp : c ≠ 0 := by
    intro hc
    rw [hc] at him
    norm_num at him
  have ha_mul : a * (period J).im = -(period J).re := by
    have h := congrArg (fun t : ℝ => t * (period J).im) hre
    change ((period J).re * c + a) * (period J).im =
      0 * (period J).im at h
    have h' : ((period J).re * c + a) * (period J).im = 0 := by
      simpa using! h
    calc
      a * (period J).im =
          ((period J).re * c + a) * (period J).im -
            (period J).re * (c * (period J).im) := by ring
      _ = 0 - (period J).re * 1 := by rw [h', hcy]
      _ = -(period J).re := by ring
  have ha : a = -(period J).re / (period J).im := by
    rw [eq_div_iff hy]
    exact ha_mul
  have hd_neg : d = -a := by
    have hfac : c * (a + d) = 0 := by
      calc
        c * (a + d) = c * a + d * c := by ring
        _ = 0 := hsq10
    have h := (mul_eq_zero.mp hfac).resolve_left hcp
    linarith
  have hd_mul : d * (period J).im = (period J).re := by
    calc
      d * (period J).im = -(a * (period J).im) := by rw [hd_neg]; ring
      _ = -(-(period J).re) := by rw [ha_mul]
      _ = (period J).re := by ring
  have hd : d = (period J).re / (period J).im := by
    rw [eq_div_iff hy]
    exact hd_mul
  have ha_sq : a ^ 2 * (period J).im ^ 2 = (period J).re ^ 2 := by
    calc
      a ^ 2 * (period J).im ^ 2 =
          (a * (period J).im) ^ 2 := by ring
      _ = (-(period J).re) ^ 2 := by rw [ha_mul]
      _ = (period J).re ^ 2 := by ring
  have hb_mul : b * (period J).im =
      -((period J).re ^ 2 + (period J).im ^ 2) := by
    have h := congrArg (fun t : ℝ => t * (period J).im ^ 2) hsq00
    change (a * a + b * c) * (period J).im ^ 2 =
      (-1) * (period J).im ^ 2 at h
    calc
      b * (period J).im = b * (c * (period J).im) * (period J).im := by
        rw [hcy]
        ring
      _ = b * c * (period J).im ^ 2 := by ring
      _ = (a * a + b * c) * (period J).im ^ 2 -
          a ^ 2 * (period J).im ^ 2 := by ring
      _ = (-1) * (period J).im ^ 2 -
          a ^ 2 * (period J).im ^ 2 := by rw [h]
      _ = -((period J).re ^ 2 + (period J).im ^ 2) := by
        rw [ha_sq]
        ring
  have hb : b = -((period J).re ^ 2 + (period J).im ^ 2) /
      (period J).im := by
    rw [eq_div_iff hy]
    exact hb_mul
  have hc : c = 1 / (period J).im := by
    rw [eq_div_iff hy]
    exact hcy
  ext i j
  fin_cases i <;> fin_cases j
  · calc
      coordinateMatrix (period J) 0 0 =
          -((period J).re / (period J).im) := by
            simp [coordinateMatrix]
      _ = a := by simpa only [neg_div] using! ha.symm
  · calc
      coordinateMatrix (period J) 0 1 =
          -((period J).re ^ 2 + (period J).im ^ 2) /
            (period J).im := by
            simp [coordinateMatrix]
            ring
      _ = b := hb.symm
  · simpa [coordinateMatrix, c] using! hc.symm
  · simpa [coordinateMatrix, d] using! hd.symm

end StandardModularPeriodCoordinate
end VasiuICM
