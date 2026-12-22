import RequestProject.Vasiu.StandardModularFullLevelComplexReduction

/-!
# The represented modular Hodge period coordinate

For an actual point of the represented modular conjugacy class, the lower-left
matrix coefficient is nonzero.  Thus the usual period coordinate
`τ = (i - a) / c` is defined directly from the represented complex structure
`J = [[a, b], [c, -a]]`.  This is the first algebraic step toward the analytic
comparison of the normalized rational Hodge quotient with complex elliptic
moduli; no modular-function or canonical-model theorem is asserted here.
-/

namespace VasiuICM
namespace StandardModularHodgePeriod

open ModularCurveShimura

abbrev HodgeMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Every represented modular Hodge complex structure squares to `-1`. -/
theorem hodgeMatrix_sq (J : HodgeDomain) :
    (J.1 : HodgeMatrix) * (J.1 : HodgeMatrix) =
      -(1 : HodgeMatrix) := by
  obtain ⟨g, hg⟩ := J.2
  have hsq := ModularCurveShimura.hImaginaryMatrix_sq
  have hg' : (J.1 : HodgeMatrix) =
      (g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
        ((g⁻¹ : RealGL2) : HodgeMatrix) := by
    simpa only [Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_inv] using
      congrArg (fun z : RealGL2 => (z : HodgeMatrix)) hg
  calc
    (J.1 : HodgeMatrix) * (J.1 : HodgeMatrix) =
        ((g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
          ((g⁻¹ : RealGL2) : HodgeMatrix)) *
          ((g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
            ((g⁻¹ : RealGL2) : HodgeMatrix)) := by rw [hg']
    _ = (g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
          (((g⁻¹ : RealGL2) : HodgeMatrix) * (g : HodgeMatrix)) *
          (hImaginaryMatrix : HodgeMatrix) *
          ((g⁻¹ : RealGL2) : HodgeMatrix) := by
      simp only [Matrix.mul_assoc]
    _ = (g : HodgeMatrix) * (hImaginaryMatrix : HodgeMatrix) *
          (hImaginaryMatrix : HodgeMatrix) *
          ((g⁻¹ : RealGL2) : HodgeMatrix) := by
      rw [show ((g⁻¹ : RealGL2) : HodgeMatrix) * (g : HodgeMatrix) =
        (1 : HodgeMatrix) by
          simpa only [Matrix.GeneralLinearGroup.coe_mul,
            Matrix.GeneralLinearGroup.coe_inv] using!
            congrArg (fun z : RealGL2 => (z : HodgeMatrix))
              (inv_mul_cancel g)]
      simp
    _ = (g : HodgeMatrix) * ((hImaginaryMatrix : HodgeMatrix) *
          (hImaginaryMatrix : HodgeMatrix)) *
          ((g⁻¹ : RealGL2) : HodgeMatrix) := by
      simp only [Matrix.mul_assoc]
    _ = (g : HodgeMatrix) * (-(1 : HodgeMatrix)) *
          ((g⁻¹ : RealGL2) : HodgeMatrix) := by rw [hsq]
    _ = -(1 : HodgeMatrix) := by simp

/-- The lower-left coefficient of an actual modular Hodge point is nonzero. -/
theorem hodgeMatrix_lowerLeft_ne_zero (J : HodgeDomain) :
    (J.1 : HodgeMatrix) 1 0 ≠ 0 := by
  intro hc
  have hsq := congrArg (fun M : HodgeMatrix => M 0 0)
    (hodgeMatrix_sq J)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hc, mul_zero, add_zero,
    Matrix.neg_apply, Matrix.one_apply, if_pos] at hsq
  nlinarith [sq_nonneg ((J.1 : HodgeMatrix) 0 0)]

/-- The actual period coordinate attached to a represented Hodge point. -/
noncomputable def period (J : HodgeDomain) : ℂ :=
  (Complex.I - (J.1 : HodgeMatrix) 0 0) /
    (J.1 : HodgeMatrix) 1 0

/-- The period coordinate is characterized by its eigenvector equation. -/
theorem period_mul_lowerLeft_add_diag (J : HodgeDomain) :
    period J * (J.1 : HodgeMatrix) 1 0 +
      (J.1 : HodgeMatrix) 0 0 = Complex.I := by
  rw [period, div_mul_cancel₀]
  · ring
  · exact_mod_cast hodgeMatrix_lowerLeft_ne_zero J

/-- The period coordinate is not real, so it determines a genuine complex
period lattice rather than a degenerate real ratio. -/
theorem period_im_ne_zero (J : HodgeDomain) :
    (period J).im ≠ 0 := by
  rw [period, div_eq_mul_inv]
  simp only [Complex.sub_im, Complex.I_im, Complex.ofReal_im,
    Complex.mul_im, Complex.inv_im, Complex.inv_re]
  simp only [Complex.ofReal_re, sub_zero, one_mul, neg_zero]
  simp
  exact_mod_cast hodgeMatrix_lowerLeft_ne_zero J

private theorem mobius_formula (a b c d α β γ δ e : ℝ) (z : ℂ)
    (heq : e = α * δ - β * γ)
    (he : e ≠ 0)
    (hC :
      ((γ * a + δ * c) * δ + (γ * b + δ * d) * (-γ)) ≠ 0)
    (hz : z * (c : ℂ) + (a : ℂ) = Complex.I)
    (hz2 : (b : ℂ) + (d : ℂ) * z = Complex.I * z) :
    (Complex.I - (e⁻¹ : ℂ) *
        (((α * a + β * c) * δ + (α * b + β * d) * (-γ) : ℝ) : ℂ)) /
        ((e⁻¹ : ℂ) *
          (((γ * a + δ * c) * δ + (γ * b + δ * d) * (-γ) : ℝ) : ℂ)) =
      ((α : ℂ) * z - (β : ℂ)) / ((δ : ℂ) - (γ : ℂ) * z) := by
  let C : ℝ := (γ * a + δ * c) * δ + (γ * b + δ * d) * (-γ)
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hD : (δ : ℂ) - (γ : ℂ) * z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hreal := congrArg Complex.re h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero] at him
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero] at hreal
    by_cases hγ : γ = 0
    · have hδ : δ = 0 := by simpa [hγ] using! hreal
      apply he
      rw [heq, hγ, hδ]
      ring
    · have hz_im : z.im = 0 := by
        have hmul : γ * z.im = 0 := by simpa using! him
        exact (mul_eq_zero.mp hmul).resolve_left hγ
      have hz_im_eq := congrArg Complex.im hz
      simp [hz_im] at hz_im_eq
  have he' : (e⁻¹ : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero he
  have hden : (e⁻¹ : ℂ) * (C : ℂ) ≠ 0 := mul_ne_zero he' hC'
  change (Complex.I - (e⁻¹ : ℂ) *
      (((α * a + β * c) * δ + (α * b + β * d) * (-γ) : ℝ) : ℂ)) /
        ((e⁻¹ : ℂ) * (C : ℂ)) = _
  apply (div_eq_iff hden).2
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hD).2
  field_simp [he]
  rw [heq]
  dsimp [C] at *
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg] at *
  ring_nf at *
  linear_combination
    (-((α : ℂ) * (δ : ℂ) - (β : ℂ) * (γ : ℂ)) * (δ : ℂ)) * hz +
    (((α : ℂ) * (δ : ℂ) - (β : ℂ) * (γ : ℂ)) * (γ : ℂ)) * hz2

private theorem period_second_eigenvector (J : HodgeDomain) :
    ((J.1 : HodgeMatrix) 0 1 : ℂ) +
        ((J.1 : HodgeMatrix) 1 1 : ℂ) * period J =
      Complex.I * period J := by
  have hsq := hodgeMatrix_sq J
  have hsq00R :
      (J.1 : HodgeMatrix) 0 0 * (J.1 : HodgeMatrix) 0 0 +
        (J.1 : HodgeMatrix) 0 1 * (J.1 : HodgeMatrix) 1 0 = -1 := by
    have h := congrArg (fun M : HodgeMatrix => M 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using! h
  have hsq10R :
      (J.1 : HodgeMatrix) 1 0 * (J.1 : HodgeMatrix) 0 0 +
        (J.1 : HodgeMatrix) 1 1 * (J.1 : HodgeMatrix) 1 0 = 0 := by
    have h := congrArg (fun M : HodgeMatrix => M 1 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using! h
  have hsq00 :
      ((J.1 : HodgeMatrix) 0 0 : ℂ) * ((J.1 : HodgeMatrix) 0 0 : ℂ) +
        ((J.1 : HodgeMatrix) 0 1 : ℂ) * ((J.1 : HodgeMatrix) 1 0 : ℂ) = -1 := by
    exact_mod_cast hsq00R
  have hsq10 :
      ((J.1 : HodgeMatrix) 1 0 : ℂ) * ((J.1 : HodgeMatrix) 0 0 : ℂ) +
        ((J.1 : HodgeMatrix) 1 1 : ℂ) * ((J.1 : HodgeMatrix) 1 0 : ℂ) = 0 := by
    exact_mod_cast hsq10R
  have hc : ((J.1 : HodgeMatrix) 1 0 : ℂ) ≠ 0 := by
    exact_mod_cast hodgeMatrix_lowerLeft_ne_zero J
  have htraceprod :
      ((J.1 : HodgeMatrix) 1 0 : ℂ) *
        (((J.1 : HodgeMatrix) 0 0 : ℂ) + ((J.1 : HodgeMatrix) 1 1 : ℂ)) = 0 := by
    linear_combination hsq10
  have htrace : ((J.1 : HodgeMatrix) 1 1 : ℂ) =
      -((J.1 : HodgeMatrix) 0 0 : ℂ) := by
    exact eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp htraceprod).resolve_left hc)
  rw [period]
  field_simp [hc]
  rw [htrace]
  ring_nf
  rw [Complex.I_sq]
  linear_combination hsq00

/-- The actual rational conjugation action on represented modular Hodge points. -/
noncomputable def rationalConjugateHodgePoint
    (q : RationalGL2) (J : HodgeDomain) : HodgeDomain :=
  ⟨rationalToRealGL2 q * J.1 * (rationalToRealGL2 q)⁻¹,
    hodgeConjugacyClass_conjugation_stable J.2 (rationalToRealGL2 q)⟩

/-- The represented Hodge period has the rational Möbius covariance dictated by
the actual `GL₂(ℚ)` conjugation action on the Hodge domain. -/
theorem period_rational_conjugation
    (q : RationalGL2) (J : HodgeDomain) :
    period (rationalConjugateHodgePoint q J) =
      (((rationalToRealGL2 q : HodgeMatrix) 0 0 : ℂ) * period J -
          ((rationalToRealGL2 q : HodgeMatrix) 0 1 : ℂ)) /
        (((rationalToRealGL2 q : HodgeMatrix) 1 1 : ℂ) -
          ((rationalToRealGL2 q : HodgeMatrix) 1 0 : ℂ) * period J) := by
  let Q : RealGL2 := rationalToRealGL2 q
  let j : HodgeMatrix := J.1
  let qM : HodgeMatrix := Q
  let K : HodgeDomain := rationalConjugateHodgePoint q J
  have hdet : Matrix.det qM ≠ 0 := by
    exact (Matrix.GeneralLinearGroup.det Q).ne_zero
  have hqinv : ((Q⁻¹ : RealGL2) : HodgeMatrix) =
      (Matrix.det qM)⁻¹ •
        !![qM 1 1, -qM 0 1; -qM 1 0, qM 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  have hK00 : (K.1 : HodgeMatrix) 0 0 =
      (Matrix.det qM)⁻¹ *
        ((qM 0 0 * j 0 0 + qM 0 1 * j 1 0) * qM 1 1 +
          (qM 0 0 * j 0 1 + qM 0 1 * j 1 1) * (-qM 1 0)) := by
    change (qM * j * ((Q⁻¹ : RealGL2) : HodgeMatrix)) 0 0 = _
    rw [hqinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hK10 : (K.1 : HodgeMatrix) 1 0 =
      (Matrix.det qM)⁻¹ *
        ((qM 1 0 * j 0 0 + qM 1 1 * j 1 0) * qM 1 1 +
          (qM 1 0 * j 0 1 + qM 1 1 * j 1 1) * (-qM 1 0)) := by
    change (qM * j * ((Q⁻¹ : RealGL2) : HodgeMatrix)) 1 0 = _
    rw [hqinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hK10_ne : (K.1 : HodgeMatrix) 1 0 ≠ 0 :=
    hodgeMatrix_lowerLeft_ne_zero K
  have hC :
      ((qM 1 0 * j 0 0 + qM 1 1 * j 1 0) * qM 1 1 +
        (qM 1 0 * j 0 1 + qM 1 1 * j 1 1) * (-qM 1 0)) ≠ 0 := by
    intro h
    apply hK10_ne
    rw [hK10, h]
    simp
  have hz : period J * (j 1 0 : ℂ) + (j 0 0 : ℂ) = Complex.I := by
    simpa [j] using! period_mul_lowerLeft_add_diag J
  have hz2 : (j 0 1 : ℂ) + (j 1 1 : ℂ) * period J =
      Complex.I * period J := by
    simpa [j] using! period_second_eigenvector J
  have hformula := mobius_formula
    (j 0 0) (j 0 1) (j 1 0) (j 1 1)
    (qM 0 0) (qM 0 1) (qM 1 0) (qM 1 1) (Matrix.det qM)
    (period J) (by rw [Matrix.det_fin_two]) (hdet) hC hz hz2
  change period K = _
  rw [period, hK00, hK10]
  simpa [j, qM, K, rationalConjugateHodgePoint,
    Complex.ofReal_mul] using hformula

end StandardModularHodgePeriod
end VasiuICM
